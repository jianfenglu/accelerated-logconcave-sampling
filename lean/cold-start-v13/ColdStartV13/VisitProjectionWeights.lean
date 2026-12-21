import ColdStartV13.VisitOuterArithmetic

/-!
# A counted generator for physical array weights

This is the physical tree only, omitting zero-weight root endpoints.
A level takes the previous stored products and extends each by one local
quadrature weight. Paths follow the traversal convention (latest edge
first). There is no recursion into reference/auxiliary subtrees here.
-/

namespace ColdStartV13.VisitProjectionWeights

open VisitArithmetic VisitController VisitGrid VisitRuleArithmetic VisitTableArithmetic
open VisitChargedTraversal VisitRoutingArithmetic VisitOuterArithmetic

noncomputable section

abbrev WeightedPath (p : ℕ) := List (Edge p) × ℝ

def rootWeights (p : ℕ) : List (WeightedPath p) :=
  (rootIndices p).map fun i : Clock p => ([.root i.val], Quadrature.fejer (gridN p) i)

def localWeights (p : ℕ) : List (Clock p × ℝ) :=
  (List.finRange ((2^p)^2+1)).map fun i => (i,outputWeight p i)

def nextLevel {p : ℕ} (locals : List (Clock p × ℝ)) (prev : List (WeightedPath p)) :
    List (WeightedPath p) :=
  prev.flatMap fun (path,w) => locals.map fun (i,c) => (.output i.val::path,w*c)

def weightLevels {p : ℕ} (locals : List (Clock p × ℝ)) :
    ℕ → List (WeightedPath p) → List (WeightedPath p)
  | 0, _ => []
  | k+1, prev => prev ++ weightLevels locals k (nextLevel locals prev)

def physicalWeights (p H : ℕ) : List (WeightedPath p) :=
  weightLevels (localWeights p) (H-1) (rootWeights p)

def rootWeightsRun (p : ℕ) : Exec (List (WeightedPath p)) :=
  (rootIndicesRun p).thenDo fun ix =>
    mapRun (fun i : Clock p => (fejerRun (2*p) (gridN p) i).thenDo fun w =>
      Exec.pure ([.root i.val],w)) ix

def localWeightsRun (p : ℕ) : Exec (List (Clock p × ℝ)) :=
  mapRun (fun i : Clock p => (clenshawCurtisRun (2*p) (gridN p) i).thenDo fun w =>
    Exec.pure (i,w)) (List.finRange ((2^p)^2+1))

def childWeightsRun {p : ℕ} (parent : WeightedPath p) (locals : List (Clock p × ℝ)) :
    Exec (List (WeightedPath p)) :=
  mapRun (fun (i,w) => (opMul parent.2 w).thenDo fun prod =>
    Exec.pure (.output i.val::parent.1,prod)) locals

def nextLevelRun {p : ℕ} (locals : List (Clock p × ℝ)) (prev : List (WeightedPath p)) :
    Exec (List (WeightedPath p)) :=
  (mapRun (fun parent => childWeightsRun parent locals) prev).thenDo fun lists =>
    Exec.pure lists.flatten

def weightLevelsRun {p : ℕ} (locals : List (Clock p × ℝ)) :
    ℕ → List (WeightedPath p) → Exec (List (WeightedPath p))
  | 0, _ => Exec.pure []
  | 1, prev => Exec.pure prev
  | k+2, prev => (nextLevelRun locals prev).thenDo fun child =>
    (weightLevelsRun locals (k+1) child).thenDo fun rest => Exec.pure (prev++rest)

def physicalWeightsRun (p H : ℕ) : Exec (List (WeightedPath p)) :=
  (rootWeightsRun p).thenDo fun roots =>
    (localWeightsRun p).thenDo fun locals => weightLevelsRun locals (H-1) roots

theorem rootWeightsRun_exact {p : ℕ} (hp : 1 ≤ p) :
    (rootWeightsRun p).value = rootWeights p := by
  have ho : Quadrature.order (gridN p) = 2^(2*p) := by
    rw [order_gridN p hp, Nat.mul_comm 2 p, pow_mul]
  simp only [rootWeightsRun, rootWeights, rootIndicesRun_exact, Exec.thenDo,
    Exec.pure, mapRun_exact, fejerRun_exact ho]

theorem localWeightsRun_exact {p : ℕ} (hp : 1 ≤ p) :
    (localWeightsRun p).value = localWeights p := by
  simp only [localWeightsRun, localWeights, mapRun_exact, Exec.thenDo, Exec.pure, outputWeightRun_exact hp]

theorem childWeightsRun_exact {p : ℕ} (parent : WeightedPath p) (locals : List (Clock p × ℝ)) :
    (childWeightsRun parent locals).value =
      locals.map fun (i,c) => (.output i.val::parent.1,parent.2*c) := by
  simp only [childWeightsRun, mapRun_exact, Exec.thenDo, Exec.pure, opMul]

theorem nextLevelRun_exact {p : ℕ} (locals : List (Clock p × ℝ)) (prev : List (WeightedPath p)) :
    (nextLevelRun locals prev).value = nextLevel locals prev := by
  simp only [nextLevelRun, Exec.thenDo, Exec.pure, mapRun_exact, childWeightsRun_exact, nextLevel]
  induction prev with
  | nil => rfl
  | cons a as ih =>
    rcases a with ⟨path,w⟩
    simp [ih]

theorem weightLevelsRun_exact {p : ℕ} (locals : List (Clock p × ℝ))
    (k : ℕ) (prev : List (WeightedPath p)) :
    (weightLevelsRun locals k prev).value = weightLevels locals k prev := by
  induction k generalizing prev with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simp [weightLevelsRun, weightLevels, Exec.pure]
    | succ k => simp [weightLevelsRun, weightLevels, Exec.thenDo, Exec.pure, ih, nextLevelRun_exact]

theorem physicalWeightsRun_exact {p : ℕ} (hp : 1 ≤ p) (H : ℕ) :
    (physicalWeightsRun p H).value = physicalWeights p H := by
  simp only [physicalWeightsRun, Exec.thenDo, rootWeightsRun_exact hp, localWeightsRun_exact hp,
    weightLevelsRun_exact, physicalWeights]

private theorem mapRun_cost_eq {I E : Type*} (run : I → Exec E) (is : List I)
    (b : ℕ) (h : ∀ i ∈ is, (run i).tape.length = b) :
    (mapRun run is).tape.length = is.length*b := by
  induction is with
  | nil => simp [mapRun, Exec.pure]
  | cons i is ih =>
    simp only [mapRun, Exec.thenDo, Exec.pure, List.append_nil, List.length_append, List.length_cons]
    rw [h i List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj)), Nat.add_mul, one_mul]
    omega

theorem nextLevel_length {p : ℕ} (locals : List (Clock p × ℝ)) (prev : List (WeightedPath p)) :
    (nextLevel locals prev).length = prev.length*locals.length := by
  induction prev with
  | nil => simp [nextLevel]
  | cons parent prev ih =>
    rcases parent with ⟨path,w⟩
    simp only [nextLevel, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.add_mul, one_mul]
    rw [← nextLevel, ih]
    omega

theorem nextLevelRun_count {p : ℕ} (locals : List (Clock p × ℝ)) (prev : List (WeightedPath p)) :
    (nextLevelRun locals prev).tape.length = (nextLevel locals prev).length := by
  simp only [nextLevelRun, Exec.thenDo, Exec.pure, List.append_nil, nextLevel_length]
  apply mapRun_cost_eq
  intro parent _
  unfold childWeightsRun
  exact (mapRun_cost_eq _ _ 1 (fun i _ => by cases i; rfl)).trans (Nat.mul_one _)

theorem weightLevelsRun_count_exact {p : ℕ} (locals : List (Clock p × ℝ))
    (k : ℕ) (xs : List (WeightedPath p)) :
    (weightLevelsRun locals (k+1) xs).tape.length+xs.length =
      (weightLevels locals (k+1) xs).length := by
  induction k generalizing xs with
  | zero => simp [weightLevelsRun, weightLevels, Exec.pure]
  | succ a ha =>
    let ys := nextLevel locals xs
    have hR := show weightLevelsRun locals (a+1+1) xs =
        (nextLevelRun locals xs).thenDo (fun child =>
          (weightLevelsRun locals (a+1) child).thenDo (fun rest => Exec.pure (xs++rest))) from rfl
    have hW : (weightLevels locals (a+1+1) xs).length =
        xs.length+(weightLevels locals (a+1) ys).length := by
      change (xs++weightLevels locals (a+1) ys).length = _
      exact List.length_append
    rw [hR, hW]
    simp only [Exec.thenDo, Exec.pure, List.append_nil, List.length_append, nextLevelRun_exact,
      nextLevelRun_count]
    change ys.length+(weightLevelsRun locals (a+1) ys).tape.length+xs.length =
      xs.length+(weightLevels locals (a+1) ys).length
    have hh := ha ys
    omega

theorem weightLevelsRun_count {p : ℕ} (locals : List (Clock p × ℝ))
    (k : ℕ) (prev : List (WeightedPath p)) :
    (weightLevelsRun locals k prev).tape.length ≤ (weightLevels locals k prev).length := by
  cases k with
  | zero => rfl
  | succ k => have h := weightLevelsRun_count_exact locals k prev; omega

theorem weightLevels_length_bound {p a : ℕ} (locals : List (Clock p × ℝ)) (h : locals.length ≤ a)
    (ha : 1 ≤ a) (k : ℕ) (xs : List (WeightedPath p)) :
    (weightLevels locals k xs).length ≤ k*xs.length*a^k := by
  induction k generalizing xs with
  | zero => simp [weightLevels]
  | succ k ih =>
    rw [weightLevels, List.length_append]
    have h1 : xs.length ≤ xs.length*a^(k+1) :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos ha)
    have h2 : (weightLevels locals k (nextLevel locals xs)).length ≤ k*xs.length*a^(k+1) := calc
      _ ≤ k*(nextLevel locals xs).length*a^k := ih _
      _ = k*(xs.length*locals.length)*a^k := by rw [nextLevel_length]
      _ ≤ k*(xs.length*a)*a^k := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))
      _ = _ := by ring
    exact (Nat.add_le_add h1 h2).trans_eq (by ring)

theorem physicalWeights_length_bound (p H : ℕ) :
    (physicalWeights p H).length ≤ (H-1)*(((2^p)^2+1)^(H-1+1)) := by
  let a := ((2^p)^2+1:ℕ)
  have h : (localWeights p).length ≤ a := by simp [localWeights,a]
  have ha : 1 ≤ a := by unfold a; omega
  have hx : (rootWeights p).length ≤ a := by
    simp only [rootWeights, List.length_map, rootIndices]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  unfold physicalWeights
  exact ((weightLevels_length_bound _ h ha _ _).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx))).trans_eq (by unfold a; ring)

def weightPrepCap (p : ℕ) : ℕ :=
  let C := (2^p)^2
  6*p+gridN p*(6*gridN p*C+7)+C+11

theorem rootWeightsRun_count (p : ℕ) :
    (rootWeightsRun p).tape.length ≤ ((2^p)^2+1)*weightPrepCap p := by
  let a := ((2^p)^2+1:ℕ)
  let wr := fun i : Clock p => (fejerRun (2*p) (gridN p) i).thenDo fun w =>
    Exec.pure (([.root i.val],w) : WeightedPath p)
  have hn : (rootIndicesRun p).value.length ≤ a := by
    rw [rootIndicesRun_exact]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have hW (i : Clock p) :
      (wr i).tape.length ≤ weightPrepCap p-3 := by
    have hw := fejerRun_cost_le (2*p) (gridN p) i
    have hi := Nat.le_of_lt_succ i.isLt
    have hm := Nat.mul_le_mul_left (6*gridN p) hi
    have hG := Nat.mul_le_mul_left (gridN p) (Nat.add_le_add_right hm 7)
    simp only [wr, Exec.thenDo, Exec.pure, List.append_nil, weightPrepCap]
    omega
  have hmap := (mapRun_cost_le wr _ _ (fun i _ => hW i)).trans (Nat.mul_le_mul_right _ hn)
  have hi : (rootIndicesRun p).tape.length ≤ 3*a := rootIndicesRun_count p
  have hs : weightPrepCap p-3+3 = weightPrepCap p := by
    apply Nat.sub_add_cancel
    dsimp [weightPrepCap]
    omega
  simp only [rootWeightsRun, Exec.thenDo, List.length_append]
  change _ + (mapRun wr (rootIndicesRun p).value).tape.length ≤ _
  exact (Nat.add_le_add hi hmap).trans_eq (calc
    _ = a*(weightPrepCap p-3+3) := by ring
    _ = _ := by rw [hs])

theorem localWeightsRun_count (p : ℕ) :
    (localWeightsRun p).tape.length ≤ ((2^p)^2+1)*weightPrepCap p := by
  unfold localWeightsRun
  apply (mapRun_cost_le _ _ (weightPrepCap p) ?_).trans_eq
  · rw [List.length_finRange]
  · intro i _
    have hw := clenshawCurtisRun_cost_le (2*p) (gridN p) i
    have hi := Nat.le_of_lt_succ i.isLt
    have hm := Nat.mul_le_mul_left (6*gridN p) hi
    have hG := Nat.mul_le_mul_left (gridN p) (Nat.add_le_add_right hm 7)
    simp only [Exec.thenDo, Exec.pure, List.append_nil, weightPrepCap]
    omega

theorem physicalWeightsRun_count {p : ℕ} (hp : 1 ≤ p) (H : ℕ) :
    (physicalWeightsRun p H).tape.length ≤
      2*(((2^p)^2+1)*weightPrepCap p)+(physicalWeights p H).length := by
  have ha := rootWeightsRun_count p
  have hb := localWeightsRun_count p
  have hc := weightLevelsRun_count (localWeights p) (H-1) (rootWeights p)
  simp only [physicalWeightsRun, Exec.thenDo, List.length_append, rootWeightsRun_exact hp,
    localWeightsRun_exact hp, physicalWeights]
  omega

def physicalProjectRun {p d : ℕ} (H : ℕ) (P : Vec d) (s : ℝ)
    (base : List (Vec d)) : Exec (List (Vec d)) :=
  (physicalWeightsRun p H).thenDo fun weights => projectRun P s (weights.map Prod.snd) base

theorem physicalProjectRun_exact {p d : ℕ} (hp : 1 ≤ p) (H : ℕ) (P : Vec d) (s : ℝ)
    (base : List (Vec d)) :
    (physicalProjectRun (p:=p) H P s base).value =
      conditionalArray P (projectionDirection s ((physicalWeights p H).map Prod.snd)) base := by
  simp only [physicalProjectRun, Exec.thenDo, physicalWeightsRun_exact hp, projectRun_exact]

theorem physicalProjectRun_count {p d : ℕ} (hp : 1 ≤ p) (H : ℕ) (P : Vec d) (s : ℝ)
    (base : List (Vec d)) :
    (physicalProjectRun (p:=p) H P s base).tape.length ≤
      2*(((2^p)^2+1)*weightPrepCap p)+4*(physicalWeights p H).length+5+d*(5*base.length+1) := by
  have hc := projectRun_count P s ((physicalWeights p H).map Prod.snd) base
  rw [List.length_map] at hc
  have hw := physicalWeightsRun_count hp H
  simp only [physicalProjectRun, Exec.thenDo, List.length_append, physicalWeightsRun_exact hp]
  omega


end
end ColdStartV13.VisitProjectionWeights
