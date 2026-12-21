import ColdStartV13.FallbackDenseSearch
import ColdStartV13.V13FallbackTransport
import ColdStartV13.V13RoundingCertificates

/-!
# Charge the gradient transformations used in the fallback

The gradient returned from the raw oracle is passed once to each caller.
Only the user's oracle is excluded from the scalar tapes below; its calls
are counted by the separate theorems on actual search.
-/

namespace ColdStartV13.FallbackChargedSearch

open Matrix InnerProductSpace
open ColdStartV13.VisitArithmetic ColdStartV13.VisitController ColdStartV13.VisitVectorArithmetic
open ColdStartV13.FallbackDenseUpdate ColdStartV13.FallbackDenseSearch ColdStartV13.ProxEllipsoid
open ColdStartV13.RoundingController
open scoped RealInnerProductSpace

noncomputable section

def scaleRun {d : ℕ} (a : ℝ) (x : Vec d) : Exec (Vec d) :=
  vectorize d (fun i => opMul a (x i))

theorem scaleRun_value {d : ℕ} (a : ℝ) (x : Vec d) : (scaleRun a x).value = a • x := by
  rw [scaleRun,vectorize_exact]
  rfl

theorem scaleRun_cost {d : ℕ} (a : ℝ) (x : Vec d) : (scaleRun a x).tape.length ≤ d := by
  simpa only [scaleRun,mul_one] using vectorize_cost_le d (fun i => opMul a (x i)) 1 (fun _ => le_rfl)

def normalizedRun {d : ℕ} (g : Vec d → Vec d) (a b : ℝ) (x : Vec d) : Exec (Vec d) :=
  (scaleRun a x).thenDo fun p => scaleRun b (g p)

theorem normalizedRun_cost {d : ℕ} (g : Vec d → Vec d) (a b : ℝ) (x : Vec d) :
    (normalizedRun g a b x).tape.length ≤ 2*d := by
  simp only [normalizedRun,Exec.thenDo,List.length_append]
  have h₁ := scaleRun_cost a x
  have h₂ := scaleRun_cost b (g (scaleRun a x).value)
  omega

def roundedOracleRun {d : ℕ} (g : Vec d → Vec d) (T : Matrix (Fin d) (Fin d) ℝ)
    (σ : ℝ) (x y : Vec d) : Exec (Vec d) :=
  (matVecRun T y).thenDo fun v =>
    (matVecRun Tᵀ (g v)).thenDo fun w =>
      vectorize d (fun i => (opMul σ (y i)).thenDo fun p =>
        (opAdd (w i) p).thenDo fun q =>
          (opSub (y i) (x i)).thenDo fun r => opAdd q r)

theorem roundedOracleRun_value {d : ℕ} (g : Vec d → Vec d) (T : Matrix (Fin d) (Fin d) ℝ)
    (σ : ℝ) (x y : Vec d) :
    (roundedOracleRun g T σ x y).value = (Tᵀ *ᵥ g (T *ᵥ y)) + σ • y + (y-x) := by
  simp only [roundedOracleRun,Exec.thenDo,matVecRun_exact,vectorize_exact,opMul,opAdd,opSub]
  rfl

theorem roundedOracleRun_cost {d : ℕ} (g : Vec d → Vec d) (T : Matrix (Fin d) (Fin d) ℝ)
    (σ : ℝ) (x y : Vec d) :
    (roundedOracleRun g T σ x y).tape.length ≤ 4*d^2+4*d := by
  let w := (matVecRun Tᵀ (g (matVecRun T y).value)).value
  have h₁ := matVecRun_cost T y
  have h₂ := matVecRun_cost Tᵀ (g (matVecRun T y).value)
  have h₃ := vectorize_cost_le d (fun i => (opMul σ (y i)).thenDo fun p =>
    (opAdd (w i) p).thenDo fun q =>
      (opSub (y i) (x i)).thenDo fun r => opAdd q r) 4
    (fun i => by norm_num [Exec.thenDo,opMul,opAdd,opSub])
  simp only [roundedOracleRun,Exec.thenDo,List.length_append]
  change (matVecRun T y).tape.length + ((matVecRun Tᵀ (g (matVecRun T y).value)).tape.length +
    (vectorize d (fun i => (opMul σ (y i)).thenDo fun p =>
      (opAdd (w i) p).thenDo fun q => (opSub (y i) (x i)).thenDo fun r => opAdd q r)).tape.length) ≤ _
  omega

def centralCharged {d : ℕ} (oracle : Vec d → Exec (Vec d)) (η : ℝ) :
    ℕ → State d → Exec (SearchResult d)
  | 0,s => (oracle s.1).thenDo fun g =>
    (residualRun η g).thenDo fun done => Exec.pure (1,if done then some s.1 else none)
  | n+1,s => (oracle s.1).thenDo fun g =>
    (residualRun η g).thenDo fun done =>
      if done then Exec.pure (1,some s.1)
      else (centeredCut s g).thenDo fun next =>
        (centralCharged oracle η n next).thenDo fun t => Exec.pure (t.1+1,t.2)

theorem centralCharged_value {d : ℕ} (oracle : Vec d → Exec (Vec d)) (η : ℝ) (n : ℕ) (s : State d) :
    (centralCharged oracle η n s).value = (centralSearchRun (fun x => (oracle x).value) η n s).value := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [centralCharged,centralSearchRun,Exec.thenDo]
    cases (residualRun η (oracle s.1).value).value <;> simp [Exec.pure,ih]

theorem centralCharged_cost {d b : ℕ} (oracle : Vec d → Exec (Vec d)) (η : ℝ) (n : ℕ) (s : State d)
    (ho : ∀ x, (oracle x).tape.length ≤ b) :
    (centralCharged oracle η n s).tape.length ≤ (n+1)*(8*d^2+7*d+13+b) := by
  induction n generalizing s with
  | zero =>
    simp only [centralCharged,Exec.thenDo,Exec.pure,List.append_nil,List.length_append,residualRun_cost,
      zero_add,one_mul]
    have h := ho s.1
    omega
  | succ n ih =>
    simp only [centralCharged,Exec.thenDo,List.length_append,residualRun_cost]
    have hf := ho s.1
    cases (residualRun η (oracle s.1).value).value
    · simp only [Bool.false_eq_true,ite_false,Exec.pure,List.append_nil,List.length_append]
      have hc := centeredCut_cost s (oracle s.1).value
      have hn := ih (centeredCut s (oracle s.1).value).value
      rw [Nat.add_mul,one_mul]
      omega
    · simp only [ite_true,Exec.pure,List.length_nil,add_zero]
      rw [Nat.add_mul,one_mul]
      omega

def testCharged {d : ℕ} (oracle : Vec d → Exec (Vec d)) (s : State d) (a : Fin d × Bool) :
    Exec (Vec d × Bool) :=
  (midpointRun s a.1 a.2).thenDo fun c =>
    (oracle c).thenDo fun g =>
      (dotRun g c).thenDo fun q => ⟨(g,decide (4 < q)),[.compare]⟩

theorem testCharged_value {d : ℕ} (oracle : Vec d → Exec (Vec d)) (s : State d) (a : Fin d × Bool) :
    (testCharged oracle s a).value = (midpointTestRun (fun x => (oracle x).value) s a).value := rfl

theorem testCharged_cost {d b : ℕ} (oracle : Vec d → Exec (Vec d)) (s : State d) (a : Fin d × Bool)
    (ho : ∀ x, (oracle x).tape.length ≤ b) : (testCharged oracle s a).tape.length ≤ 5*d+3+b := by
  have h₁ := midpointRun_cost s a.1 a.2
  have h₂ := ho (midpointRun s a.1 a.2).value
  simp only [testCharged,Exec.thenDo,List.length_append,dotRun_cost,List.length_cons,List.length_nil]
  omega

def batchCharged {d : ℕ} (oracle : Vec d → Exec (Vec d)) (s : State d) :
    List (Fin d × Bool) → Exec (Option (Vec d))
  | [] => Exec.pure none
  | a::as => (testCharged oracle s a).thenDo fun t =>
      (batchCharged oracle s as).thenDo fun r => Exec.pure (if t.2 then some t.1 else r)

theorem batchCharged_value {d : ℕ} (oracle : Vec d → Exec (Vec d)) (s : State d) (as : List (Fin d × Bool)) :
    (batchCharged oracle s as).value = (batchRun (fun x => (oracle x).value) s as).value := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [batchCharged,batchRun,Exec.thenDo,Exec.pure,testCharged_value,ih]

theorem batchCharged_cost {d b : ℕ} (oracle : Vec d → Exec (Vec d)) (s : State d) (as : List (Fin d × Bool))
    (ho : ∀ x, (oracle x).tape.length ≤ b) :
    (batchCharged oracle s as).tape.length ≤ as.length*(5*d+3+b) := by
  induction as with
  | nil => simp [batchCharged,Exec.pure]
  | cons a as ih =>
    simp only [batchCharged,Exec.thenDo,Exec.pure,List.append_nil,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    have h := testCharged_cost oracle s a ho
    omega

def shallowCharged {d : ℕ} (oracle : Vec d → Exec (Vec d)) :
    ℕ → State d → Exec (ℕ × Option (State d))
  | 0,_ => Exec.pure (0,none)
  | n+1,s => (batchCharged oracle s (requestOrder d)).thenDo fun high =>
    match high with
    | none => Exec.pure (2*d,some s)
    | some g => (shallowCut s g).thenDo fun next =>
      (shallowCharged oracle n next).thenDo fun r => Exec.pure (2*d+r.1,r.2)

theorem shallowCharged_value {d : ℕ} (oracle : Vec d → Exec (Vec d)) (n : ℕ) (s : State d) :
    (shallowCharged oracle n s).value = (shallowSearchRun (fun x => (oracle x).value) n s).value := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [shallowCharged,shallowSearchRun,Exec.thenDo,batchCharged_value]
    cases (batchRun (fun x => (oracle x).value) s (requestOrder d)).value <;> simp only [Exec.pure,ih]

theorem shallowCharged_cost {d b : ℕ} (oracle : Vec d → Exec (Vec d)) (n : ℕ) (s : State d)
    (ho : ∀ x, (oracle x).tape.length ≤ b) :
    (shallowCharged oracle n s).tape.length ≤ n*(18*d^2+11*d+16+2*d*b) := by
  induction n generalizing s with
  | zero => simp [shallowCharged,Exec.pure]
  | succ n ih =>
    have hb := batchCharged_cost oracle s (requestOrder d) ho
    rw [requestOrder_length] at hb
    have hp : 2*d*(5*d+3+b)=10*d^2+6*d+2*d*b := by ring
    rw [hp] at hb
    cases h : (batchCharged oracle s (requestOrder d)).value with
    | none =>
      simp only [shallowCharged,Exec.thenDo,h,Exec.pure,List.append_nil,Nat.add_mul,one_mul]
      omega
    | some g =>
      simp only [shallowCharged,Exec.thenDo,h,Exec.pure,List.append_nil,List.length_append,Nat.add_mul,one_mul]
      have hc := shallowCut_cost s g
      have hr := ih (shallowCut s g).value
      omega


section Actual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

local notation "Dim" => Module.finrank ℝ E
local notation "B" => stdOrthonormalBasis ℝ E

omit [CompleteSpace E] in
theorem coords_smul (a : ℝ) (x : E) : coords (a • x) = a • coords x := by
  unfold coords
  rw [map_smul]
  rfl

omit [CompleteSpace E] in
theorem coords_add (x y : E) : coords (x+y) = coords x+coords y := by
  unfold coords
  rw [map_add]
  rfl

omit [CompleteSpace E] in
theorem coords_sub (x y : E) : coords (x-y) = coords x-coords y := by
  unfold coords
  rw [map_sub]
  rfl

omit [CompleteSpace E] in
theorem coords_zero : coords (0:E) = 0 := by
  unfold coords
  rw [map_zero]
  rfl

omit [CompleteSpace E] in
theorem coords_fromCoords (x : Vec Dim) : coords (fromCoords x : E) = x := by
  unfold coords fromCoords
  rw [(B).repr.apply_symm_apply,WithLp.ofLp_toLp]

omit [CompleteSpace E] in
theorem normalizedRun_realized (g : E → E) (d κ : ℝ) (x : Vec Dim) :
    (normalizedRun (coordinateOracle g) (Real.sqrt (d*κ)) (Real.sqrt (d*κ)/d) x).value =
      coordinateOracle (V13RoundingCertificates.normalizedOracle d κ g) x := by
  obtain ⟨y,rfl⟩ : ∃ y : E, coords y = x := ⟨fromCoords x,coords_fromCoords x⟩
  simp only [normalizedRun,Exec.thenDo,scaleRun_value, ← coords_smul,coordinateOracle_realized,
    V13RoundingCertificates.normalizedOracle]

theorem roundedOracleRun_realized (g : E → E) (T : E →L[ℝ] E) (σ : ℝ) (x : E) (y : Vec Dim) :
    (roundedOracleRun (coordinateOracle g) (matrix T) σ (coords x) y).value =
      coordinateOracle (fun v => T.adjoint (g (T v))+σ • v+(v-x)) y := by
  obtain ⟨v,rfl⟩ : ∃ v : E, coords v = y := ⟨fromCoords y,coords_fromCoords y⟩
  simp only [roundedOracleRun_value,← matrix_adjoint,mulVec_coords,coordinateOracle_realized,coords_add,coords_sub,
    coords_smul]

theorem roundedOracleRun_gradient {U : E → ℝ} (hU : Differentiable ℝ U) (T : E →L[ℝ] E)
    (σ : ℝ) (x : E) (y : Vec Dim) :
    let V := fun x => U (T x)+σ*‖x‖^2/2
    (roundedOracleRun (coordinateOracle (gradient U)) (matrix T) σ (coords x) y).value =
      coordinateOracle (fun v => gradient V v+(v-x)) y := by
  intro V
  have hF : Differentiable ℝ (U ∘ T) := hU.comp T.differentiable
  have h := V13FallbackTransport.regularized_gradient hF σ
  rw [V13FallbackTransport.rounded_gradient hU T] at h
  change gradient V = (fun v => T.adjoint (gradient U (T v))+σ • v) at h
  rw [roundedOracleRun_realized,h]

end Actual

end
end ColdStartV13.FallbackChargedSearch
