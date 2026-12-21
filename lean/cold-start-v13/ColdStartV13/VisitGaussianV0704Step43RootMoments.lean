import ColdStartV13.VisitGaussianOffTreeCompareRoot
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

namespace ColdStartV13.VisitGaussianV0704Step43RootMoments
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonImpulseGrowth ColdStartV13.ImplicitRowMap
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeCompareRoot
open ColdStartV13.VisitGaussianInitialMismatch (rms linear_error)
open MeasureTheory Finset WithLp
noncomputable section
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "E" => ColdStartV13.VisitArrayConditioning.Space d

/-- Qualitative L² of each original initial contraction row and
each force stored by that same table. The source Z is its actual
rank-one conditioned Gaussian read, not necessarily independent
of subsequent physical gain coordinates. -/
theorem finite (μ : Measure Ω) [IsProbabilityMeasure μ] (C : Data d) (X : E)
    (Z : Ω→E) (hZ : MemLp Z 2 μ) :
    ∀ i,MemLp (fun w=>C.frame.rootSolve X (Z w) i) 2 μ ∧
      MemLp (fun w=>C.frame.force (rootRadius C.p i) (C.frame.rootSolve X (Z w) i)) 2 μ := by
  let F := C.frame
  let R := fun w=>rootRight C.p X (Z w)
  let S := solve (rootMatrix C.p) (fun i=>F.force (rootRadius C.p i))
    F.root_force_lip F.root_row F.root_contract
  have hr : MemLp R 2 μ := by
    apply MemLp.of_eval
    intro i
    exact (memLp_const X).add (hZ.const_smul (Quadrature.node ((2^C.p)^2) i/2))
  have hs := solve_lipschitz (rootMatrix C.p) (fun i=>F.force (rootRadius C.p i))
    F.root_force_lip F.root_row F.root_contract
  let S₀ := fun y=>S y-S 0
  have hs₀ := hs.sub (LipschitzWith.const (S 0))
  have h0 : S₀ 0=0 := sub_self _
  have m : MemLp (S ∘ R) 2 μ := by
    have e : S ∘ R=(S₀ ∘ R)+(fun _=>S 0) := by
      funext w
      exact (sub_add_cancel (S (R w)) (S 0)).symm
    rw [e]
    exact (hs₀.comp_memLp h0 hr).add (memLp_const (S 0))
  intro i
  have mi : MemLp (fun w=>F.rootSolve X (Z w) i) 2 μ := m.eval i
  let G := F.force (rootRadius C.p i)
  let G₀ := fun x=>G x-G 0
  have hl := (F.root_force_lip i).sub (LipschitzWith.const (G 0))
  have hG : G₀ 0=0 := sub_self _
  refine ⟨mi,?_⟩
  let Fᵢ := fun w=>F.rootSolve X (Z w) i
  have e : (fun w=>F.force (rootRadius C.p i) (F.rootSolve X (Z w) i))=
      (G₀ ∘ Fᵢ)+(fun _=>G 0) := by
    funext w
    exact (sub_add_cancel (G (Fᵢ w)) (G 0)).symm
  rw [e]
  exact (hl.comp_memLp hG mi).add (memLp_const (G 0))

/-- RMS creator bill at the exact root, retaining the actual
uniform bound for the force rows and no mesh/cardinality factor.
The multiplier is the original certified root row budget. -/
theorem affine {H : Type} [MeasurableSpace H] (μ : Measure H) [IsProbabilityMeasure μ] (C : Data d) (X : E)
    (Z : H→E) (hZ : MemLp Z 2 μ) (i : Clock C.p) {Qmax : ℝ} (hQmax : 0≤Qmax)
    (hCost : ∀ j,rms μ (fun w=>C.frame.force (rootRadius C.p j)
      (C.frame.rootSolve X (Z w) j))≤Qmax) :
    rms μ (fun w=>C.frame.rootSolve X (Z w) i)≤‖X‖+rms μ Z+(C.frame.rootBound:ℝ)*Qmax := by
  let c := Quadrature.node ((2^C.p)^2) i/2
  let R := fun w=>X+c • Z w
  let S := fun w=>C.frame.rootSolve X (Z w) i
  let Q := fun j w=>C.frame.force (rootRadius C.p j) (C.frame.rootSolve X (Z w) j)
  have hR : MemLp R 2 μ := (memLp_const X).add (hZ.const_smul c)
  have hM := finite μ C X Z hZ
  have hEq w : S w=R w+∑ j,rootMatrix C.p i j • Q j w :=
    C.frame.rootSolve_eq X (Z w) i
  have hLin := linear_error μ (rootMatrix C.p i) Q (fun j=>(hM j).2) R S hR (hM i).1 hEq
  have hC : |c|≤1 := by
    have h := QuadratureError.node_mem_unitInterval ((2^C.p)^2) i
    have hn : 0≤c:=by unfold c;linarith [h.1]
    rw [abs_of_nonneg hn]
    unfold c
    linarith [h.2]
  have hRMS : rms μ R≤‖X‖+rms μ Z := by
    have hv := lpNorm_add_le (g:=c • Z)
      (show MemLp (fun _ : H=>X) 2 μ from memLp_const X) (by norm_num)
    change lpNorm ((fun _ : H=>X)+(c • Z)) 2 μ≤‖X‖+rms μ Z
    refine hv.trans (add_le_add ?_ ?_)
    · rw [lpNorm_const (by norm_num) (IsProbabilityMeasure.ne_zero μ),probReal_univ,Real.one_rpow,mul_one]
    · rw [lpNorm_const_smul]
      change ‖c‖ * rms μ Z≤rms μ Z
      rw [Real.norm_eq_abs]
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg hC
  refine hLin.trans (add_le_add hRMS ?_)
  calc
    _ ≤ ∑ j,|rootMatrix C.p i j| * Qmax :=
      Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hCost j) (abs_nonneg _)
    _ ≤ _ := by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (C.frame.root_row i) hQmax

/-- The actual entering comparison state at every physical root.
Both its size and its finite moment are statements about the solved
native root, not the formal X+vZ/2 input supplied to it. -/
theorem entering (μ : Measure Ω) [IsProbabilityMeasure μ] (C : Data d) (X : E)
    (Z : Ω→E) (hZ : MemLp Z 2 μ) (i : Clock C.p) :
    MemLp (fun w=>center (initial C .physical X (Z w) i)) 2 μ := by
  simpa only [center_eq] using ((finite μ C X Z hZ i).1)

end
end ColdStartV13.VisitGaussianV0704Step43RootMoments
#print axioms ColdStartV13.VisitGaussianV0704Step43RootMoments.finite
#print axioms ColdStartV13.VisitGaussianV0704Step43RootMoments.affine
