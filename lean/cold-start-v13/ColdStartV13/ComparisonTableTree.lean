import ColdStartV13.ImplicitRowMap
import ColdStartV13.VisitProjectionWeights
import ColdStartV13.ComparisonImpulseGrowth

/-! # Traversal of the actual finite V13 comparison tables

The roots use the padded exact Fejér table, whose endpoints have no
force weight. Each child copies exactly the endpoint-gain, central-angle
slice of a fresh local cube. The parent radius and the fixed physical
speed determine the next local coefficient array. Paths follow the
implementation convention, latest edge first. -/
namespace ColdStartV13.ComparisonTableTree
open Set
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitCoefficients
open ColdStartV13.VisitProjectionWeights ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.ImplicitRowMap ColdStartV13.ComparisonImpulseGrowth
open ColdStartV13.ComparisonMomentStep
open scoped BigOperators

noncomputable section
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup D]
variable {p : ℕ} {q L : ℝ}

def rootRadius (p : ℕ) (i : Clock p) : ℝ :=
  Real.sqrt (1-(node ((2^p)^2) i/2)^2)

theorem rootRadius_bounds (p : ℕ) (i : Clock p) : 0 < rootRadius p i ∧ rootRadius p i ≤ 1 := by
  have h := node_mem_unitInterval ((2^p)^2) i
  exact ⟨Real.sqrt_pos.mpr (by nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]),
    Real.sqrt_le_one.mpr (by nlinarith)⟩

def radius (q : ℝ) (i : Clock p) (path : List (Clock p)) : ℝ :=
  rootRadius p i * (q^2)^path.length

theorem radius_bounds {q : ℝ} (hq : 0 < q) (hQ : q^2 ≤ 1/2)
    (i : Clock p) (path : List (Clock p)) : 0 < radius q i path ∧ radius q i path ≤ 1 := by
  unfold radius
  obtain ⟨hr,hr'⟩ := rootRadius_bounds p i
  exact ⟨by positivity,
    (mul_le_of_le_one_right hr.le (pow_le_one₀ (sq_nonneg q) (hQ.trans (by norm_num)))).trans hr'⟩

theorem radius_output (hq : 0 < q) (hQ : q^2 ≤ 1/2) (hp : 1 ≤ p)
    (i j : Clock p) (path : List (Clock p)) :
    radius q i path * scale p (q^2) L (outIndex j) = radius q i (j::path) := by
  rw [(out_copy hp j (sq_pos_of_pos hq) hQ L).1]
  simp only [radius,List.length_cons,pow_succ]
  ring

def rootMatrix (p : ℕ) (i j : Clock p) : ℝ :=
  rootCoeff p (node ((2^p)^2) i) j

def localMatrix (p : ℕ) (q L r : ℝ) : Cube p → Cube p → ℝ :=
  coefficient p r (1/2) (q^2) L

def rootRight (p : ℕ) (X Z : E) (i : Clock p) : E :=
  X + (node ((2^p)^2) i/2) • Z

def localRight (p : ℕ) (q L r : ℝ) (x W G : E) (j : Cube p) : E :=
  x + (r*tAt p (q^2) j) • W + (r*θAt p (q^2) L j) • G

/-- Hypotheses of the real source contraction, stated on the exact
coefficient matrices, not estimates on a substitute table. -/
structure Frame (p : ℕ) (q L : ℝ) (E : Type*) [NormedAddCommGroup E] where
  force : ℝ → E → E
  lip : NNReal
  rootBound : NNReal
  localBound : NNReal
  q_pos : 0 < q
  q_ceil : q^2 ≤ 1/2
  L_floor : 2 ≤ L
  force_lip : ∀ {r}, 0 < r → r ≤ 1 → LipschitzWith lip (force r)
  root_row : ∀ i, ∑ j, |rootMatrix p i j| ≤ (rootBound : ℝ)
  local_row : ∀ r, 0 < r → r ≤ 1 → ∀ i,
    ∑ j, |localMatrix p q L r i j| ≤ (localBound : ℝ)
  root_contract : lip*rootBound < 1
  local_contract : lip*localBound < 1

namespace Frame

variable (F : Frame p q L E)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem root_force_lip (i : Clock p) : LipschitzWith F.lip (F.force (rootRadius p i)) :=
  F.force_lip (rootRadius_bounds p i).1 (rootRadius_bounds p i).2

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem local_force_lip {r : ℝ} (h₀ : 0 < r) (h₁ : r ≤ 1) (i : Cube p) :
    LipschitzWith F.lip (F.force (r*scale p (q^2) L i)) := by
  obtain ⟨hs,hs'⟩ := scale_bounds (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor i
  exact F.force_lip (mul_pos h₀ hs) ((mul_le_of_le_one_right h₀.le hs').trans h₁)

def rootSolve (X Z : E) : Clock p → E :=
  solve (rootMatrix p) (fun i => F.force (rootRadius p i))
    F.root_force_lip F.root_row F.root_contract (rootRight p X Z)

def localSolve (r : ℝ) (h₀ : 0 < r) (h₁ : r ≤ 1) (x W G : E) : Cube p → E :=
  solve (localMatrix p q L r) (fun j => F.force (r*scale p (q^2) L j))
    (F.local_force_lip h₀ h₁) (F.local_row r h₀ h₁) F.local_contract (localRight p q L r x W G)

theorem rootSolve_eq (X Z : E) (i : Clock p) :
    F.rootSolve X Z i = rootRight p X Z i +
      ∑ j, rootMatrix p i j • F.force (rootRadius p j) (F.rootSolve X Z j) :=
  congrFun (solve_eq _ _ F.root_force_lip F.root_row F.root_contract _) i

theorem localSolve_eq (r : ℝ) (h₀ : 0 < r) (h₁ : r ≤ 1) (x W G : E) (i : Cube p) :
    F.localSolve r h₀ h₁ x W G i = localRight p q L r x W G i +
      ∑ j, localMatrix p q L r i j •
        F.force (r*scale p (q^2) L j) (F.localSolve r h₀ h₁ x W G j) :=
  congrFun (solve_eq _ _ (F.local_force_lip h₀ h₁) (F.local_row r h₀ h₁) F.local_contract _) i

abbrev Node (p : ℕ) := Clock p × List (Clock p)

def nodePath (i : Clock p) : List (Clock p) → List (Edge p)
  | [] => [.root i.val]
  | j::l => .output j.val :: nodePath i l

/-- The physical comparison tree uses W_v freshly drawn for every internal
parent, and reads G_v at that same existing physical-array label. -/
def physicalCenter (X Z : E)
    (W G : List (Edge p) → E) (i : Clock p) : List (Clock p) → E
  | [] => F.rootSolve X Z i
  | j::l =>
    let r := radius q i l
    let hr := radius_bounds F.q_pos F.q_ceil i l
    F.localSolve r hr.1 hr.2 (physicalCenter X Z W G i l)
      (W (nodePath i l)) (G (nodePath i l)) (outIndex j)

def physicalForce (X Z : E) (W G : List (Edge p) → E) (i : Clock p)
    (path : List (Clock p)) : E :=
  F.force (radius q i path) (F.physicalCenter X Z W G i path)

theorem physicalCenter_child (hp : 1 ≤ p) (X Z : E)
    (W G : List (Edge p) → E) (i j : Clock p) (path : List (Clock p)) :
    let r := radius q i path
    let hr := radius_bounds F.q_pos F.q_ceil i path
    let T := F.localSolve r hr.1 hr.2 (F.physicalCenter X Z W G i path)
      (W (nodePath i path)) (G (nodePath i path))
    F.physicalCenter X Z W G i (j::path) = T (outIndex j) ∧
    F.physicalForce X Z W G i (j::path) =
      F.force (r*scale p (q^2) L (outIndex j)) (T (outIndex j)) := by
  intro r hr T
  refine ⟨rfl,?_⟩
  unfold physicalForce
  rw [radius_output F.q_pos F.q_ceil hp]
  rfl

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem pi_eval_lipschitz {ι : Type*} [Fintype ι] (i : ι) :
    LipschitzWith 1 (fun z : ι → E => z i) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
  exact norm_le_pi_norm (x-y) i

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem pi_lipschitz {ι : Type*} [Fintype ι] {f : D → ι → E} {C : NNReal}
    (h : ∀ i, LipschitzWith C (fun z => f z i)) : LipschitzWith C f := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  exact (h i).norm_sub_le x y

omit [CompleteSpace E] in
theorem rootRight_lipschitz {X Z : D → E} {x z : NNReal}
    (hX : LipschitzWith x X) (hZ : LipschitzWith z Z) :
    LipschitzWith (x+z) (fun ω => rootRight p (X ω) (Z ω)) := by
  apply pi_lipschitz
  intro i
  apply ((hX.add (smul_lipschitz hZ _))).weaken
  have h := node_mem_unitInterval ((2^p)^2) i
  have hnorm : ‖node ((2^p)^2) i/2‖₊ ≤ 1 := by
    change ‖node ((2^p)^2) i/2‖ ≤ (1:ℝ)
    rw [Real.norm_of_nonneg (by linarith [h.1])]
    linarith [h.2]
  calc
    _ ≤ x+1*z := by gcongr
    _ = _ := by rw [one_mul]

omit [CompleteSpace E] in
theorem localRight_lipschitz (p : ℕ) (q L r : ℝ) {x W G : D → E}
    {a b c : NNReal} (hx : LipschitzWith a x) (hW : LipschitzWith b W) (hG : LipschitzWith c G) :
    ∃ K : NNReal, LipschitzWith K (fun ω => localRight p q L r (x ω) (W ω) (G ω)) := by
  let k := fun j : Cube p => a+‖r*tAt p (q^2) j‖₊*b+‖r*θAt p (q^2) L j‖₊*c
  refine ⟨∑ j, k j,pi_lipschitz fun j => ?_⟩
  apply ((hx.add (smul_lipschitz hW _)).add (smul_lipschitz hG _)).weaken
  exact Finset.single_le_sum (f:=k) (fun _ _ => bot_le) (Finset.mem_univ j)

theorem physicalCenter_lipschitz {X Z : D → E} {W G : List (Edge p) → D → E}
    {a b : NNReal} (hX : LipschitzWith a X) (hZ : LipschitzWith b Z)
    (hW : ∀ path, ∃ c : NNReal, LipschitzWith c (W path))
    (hG : ∀ path, ∃ c : NNReal, LipschitzWith c (G path))
    (i : Clock p) (path : List (Clock p)) :
    ∃ C : NNReal, LipschitzWith C
      (fun ω => F.physicalCenter (X ω) (Z ω) (fun α => W α ω) (fun α => G α ω) i path) := by
  induction path with
  | nil =>
    have hd := rootRight_lipschitz (p:=p) hX hZ
    have hS := solve_lipschitz _ _ F.root_force_lip F.root_row F.root_contract
    exact ⟨_,(pi_eval_lipschitz i).comp (hS.comp hd)⟩
  | cons j path ih =>
    obtain ⟨_,hC⟩ := ih
    obtain ⟨_,hw⟩ := hW (nodePath i path)
    obtain ⟨_,hg⟩ := hG (nodePath i path)
    let r := radius q i path
    have hr := radius_bounds F.q_pos F.q_ceil i path
    obtain ⟨_,hd⟩ := localRight_lipschitz p q L r hC hw hg
    have hS := solve_lipschitz _ _ (F.local_force_lip hr.1 hr.2) (F.local_row r hr.1 hr.2)
      F.local_contract
    exact ⟨_,(pi_eval_lipschitz (outIndex j)).comp (hS.comp hd)⟩

theorem physicalForce_lipschitz {X Z : D → E} {W G : List (Edge p) → D → E}
    {a b : NNReal} (hX : LipschitzWith a X) (hZ : LipschitzWith b Z)
    (hW : ∀ path, ∃ c : NNReal, LipschitzWith c (W path))
    (hG : ∀ path, ∃ c : NNReal, LipschitzWith c (G path))
    (i : Clock p) (path : List (Clock p)) :
    ∃ C : NNReal, LipschitzWith C
      (fun ω => F.physicalForce (X ω) (Z ω) (fun α => W α ω) (fun α => G α ω) i path) := by
  obtain ⟨_,hC⟩ := F.physicalCenter_lipschitz hX hZ hW hG i path
  obtain ⟨hr,hr'⟩ := radius_bounds F.q_pos F.q_ceil i path
  exact ⟨_,(F.force_lip hr hr').comp hC⟩

end Frame
end
end ColdStartV13.ComparisonTableTree
