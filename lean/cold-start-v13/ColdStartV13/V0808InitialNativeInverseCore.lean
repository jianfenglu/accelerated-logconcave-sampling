import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackActualRootPrice
import ColdStartV13.VisitFreshInitialPricing
import ColdStartV13.VisitFreshSlopeBudget
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Exact original root-only inverse-chart infrastructure. This module
keeps the literal Jac/lift maps and original sampled initial rectangle
control but not the separate local Taylor or pressure/entropy files. -/
namespace ColdStartV13.V0808InitialNativeInverseCore
open Set MeasureTheory
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local notation "P" => (X×E)
local notation "Op" => (E→L[ℝ]E)

def jac (ψ : P→E) (z : P) : Op := (fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ X E)
def lift (ψ : P→E) (z v : P) : P := (v.1, Ring.inverse (jac ψ z) (v.2-fderiv ℝ ψ z (v.1,0)))
omit [FiniteDimensional ℝ E] in
theorem jac_eq_fibre (ψ : P→E) (hψ : Differentiable ℝ ψ) (p : P) :
    jac ψ p=fderiv ℝ (fun a=>ψ (p.1,a)) p.2 := by
  have hi : HasFDerivAt (fun a : E=>(p.1,a)) (ContinuousLinearMap.inr ℝ X E) p.2 :=
    (hasFDerivAt_const (x:=p.2) p.1).prodMk (hasFDerivAt_id _)
  exact ((hψ p).hasFDerivAt.comp p.2 hi).fderiv.symm

private theorem inv_data (A : Op) (h : A.det≠0) :
    IsUnit A ∧ (∀ z,Ring.inverse A (A z)=z) ∧ ∀ z,A (Ring.inverse A z)=z := by
  let B := (A.toLinearMap.equivOfDetNeZero h).toContinuousLinearEquiv
  let e : Opˣ := ⟨B,B.symm,by apply ContinuousLinearMap.ext;intro x; exact B.apply_symm_apply x,
    by apply ContinuousLinearMap.ext;intro x; exact B.symm_apply_apply x⟩
  have he : (↑e : Op)=A := rfl
  have hi : Ring.inverse A=(B.symm : Op) := by rw [←he,Ring.inverse_unit];rfl
  exact ⟨⟨e,he⟩,fun z=>by rw [hi];exact B.symm_apply_apply z,fun z=>by rw [hi];exact B.apply_symm_apply z⟩

theorem lift_right (ψ : P→E) (z v : P) (hD : (jac ψ z).det≠0) :
    fderiv ℝ ψ z (lift ψ z v) = v.2 := by
  let k := (lift ψ z v).2
  have hsplit : lift ψ z v=(v.1,0)+(0,k) := by ext <;> simp [lift,k]
  rw [hsplit,map_add]
  change _ + jac ψ z k = _
  dsimp only [k,lift]
  rw [(inv_data (jac ψ z) hD).2.2 (v.2-fderiv ℝ ψ z (v.1,0))]
  abel

def liftMap (ψ : P→E) (z : P) : P→L[ℝ]P :=
  let F := ContinuousLinearMap.fst ℝ X E
  let S := ContinuousLinearMap.snd ℝ X E
  let I := ContinuousLinearMap.inl ℝ X E
  F.prod ((Ring.inverse (jac ψ z)).comp (S-((fderiv ℝ ψ z).comp I).comp F))
omit [FiniteDimensional ℝ E] in
theorem liftMap_apply (ψ : P→E) (z v : P) : liftMap ψ z v=lift ψ z v := rfl
omit [FiniteDimensional ℝ E] in
theorem norm_liftMap (ψ : P→E) (z : P) (hd : ‖fderiv ℝ ψ z‖≤3)
    (hinv : ‖Ring.inverse (jac ψ z)‖≤2) : ‖liftMap ψ z‖≤8 := by
  apply (liftMap ψ z).opNorm_le_bound (by norm_num)
  intro v
  rw [liftMap_apply]
  change max ‖v.1‖ ‖Ring.inverse (jac ψ z) (v.2-fderiv ℝ ψ z (v.1,0))‖ ≤ _
  have h₁ : ‖v.1‖≤‖v‖ := norm_fst_le _
  have h₂ : ‖v.2‖≤‖v‖ := norm_snd_le _
  have hdir : ‖(v.1,(0:E))‖ ≤ ‖v‖ := by simpa using h₁
  have hdy : ‖fderiv ℝ ψ z (v.1,0)‖≤3*‖v‖ :=
    ((fderiv ℝ ψ z).le_opNorm _).trans (mul_le_mul hd hdir (norm_nonneg _) (by norm_num))
  have hdiff : ‖v.2-fderiv ℝ ψ z (v.1,0)‖≤4*‖v‖ := (norm_sub_le _ _).trans (by linarith)
  exact max_le (by linarith [norm_nonneg v]) (((Ring.inverse (jac ψ z)).le_opNorm _).trans
    ((mul_le_mul hinv hdiff (norm_nonneg _) (by norm_num)).trans_eq (by ring)))

end
end ColdStartV13.V0808InitialNativeInverseCore
namespace ColdStartV13.V0808InitialNativeInverseCore
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonMomentStep ColdStartV13.GainActualForwardClock
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.Precision
open ColdStartV13.VisitFreshInitialPricing ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitRootMomentumInverse
open scoped NNReal ContDiff BigOperators
noncomputable section
private local instance {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedAddCommGroup (X→L[ℝ]Y) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (X→L[ℝ]Y) := ContinuousLinearMap.toNormedSpace

theorem initial_control {d A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U) (hU : ContDiff ℝ 1 U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : Space d) (hmode : ∀ x, U x₀≤U x)
    (v : ℝ) (hv : v∈Icc (0:ℝ) 1) (θ : Space d→Space d≃ᵐSpace d) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    (∀ x z, θ x z=z-∑ i,primitiveWeight p hp v i • F.force (rootRadius p i) (F.rootSolve x z i)) →
    let ψ := fun z : Space d×Space d=>θ z.1 z.2
    ContDiff ℝ 3 ψ ∧ ∀ z, 0<(jac ψ z).det ∧ ‖Ring.inverse (jac ψ z)‖≤2 ∧ ‖fderiv ℝ ψ z‖≤3 := by
  intro p F hp ht ψ
  obtain ⟨e,he,_,h3,_⟩ := actual_initial_momentum_diffeomorphism_three (depth:=0) hA hK hdy hCut hk hSC hU hLip x₀ hmode v hv
  obtain ⟨e',he',hP⟩ := actual_root_price hA hK hdy hCut hk hSC hU hLip x₀ hmode v hv
  have ee : e=e' := by funext x;ext1 z;exact (he x z).trans (he' x z).symm
  subst e'
  have heq : ψ=(fun y : Space d×Space d=> e y.1 y.2) := funext fun y=>(ht y.1 y.2).trans (he y.1 y.2).symm
  rw [heq]
  have ha1 : a A K ≤ 1 := by
    have h := scheduled_row_inputs hA hK hdy hCut
    exact pow_le_one₀ h.2.1.le (h.2.2.1.trans (by norm_num))
  have hd := h3.differentiable (by norm_num : (3:ℕ∞ω)≠0)
  refine ⟨h3,fun z=>?_⟩
  have hb := VisitFreshSlopeBudget.actual_slope_budget
    (fun y : Space d×Space d => e y.1 y.2) hd
    (fun x z x' z' => ((hP x z x' z').1).trans (mul_le_mul_of_nonneg_right ha1 (by positivity))) z.1 z.2
  rw [jac_eq_fibre _ hd z]
  exact ⟨(VisitFreshSlopeBudget.det_and_inverse hb.1).1,(VisitFreshSlopeBudget.det_and_inverse hb.1).2,hb.2⟩
#print axioms initial_control
end
end ColdStartV13.V0808InitialNativeInverseCore


#assert_standard_axioms ColdStartV13.V0808InitialNativeInverseCore.lift_right
#assert_standard_axioms ColdStartV13.V0808InitialNativeInverseCore.initial_control
