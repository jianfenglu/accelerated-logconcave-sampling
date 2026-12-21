import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialSourceScoreMatch
import ColdStartV13.VisitAmbientGainPDE
import ColdStartV13.VisitInitialReferencePDE

/-! Pin the old-position part of the continuous initial score to the
literal selected Gaussian likelihood. This is the u paid by the sharp
source Fisher, not the absolute spatial score or the whole fitted mark. -/
namespace ColdStartV13.V0808InitialOldPositionRead
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace Gradient
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.V0808InitialSourceScoreMatch (score gauss_grad)
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitInitialReferencePDE (rdens)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_contDiff stdDensity_pos)
open ColdStartV13.FisherHeatPointwise (logDensity logDensity_contDiff)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => State d n
local notation "A" => ArraySpace n d

theorem actual (P : Measure X) [IsProbabilityMeasure P] (R : X→L[ℝ]A)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hp : ∀q,0<k q)
    (b : Fin n→ℝ) (y : S) (v : X) :
    let J := fun x=>-logDensity P 1 x
    fderiv ℝ (fun z=>Real.log (raw k b z/rdens P R 0 z)) y (v,0)=
      ⟪score k J (rawRead b y),v⟫_ℝ := by
  intro J
  let Q : S→L[ℝ](X×X) := (ContinuousLinearMap.fst ℝ X A).prod
    ((lift b).adjoint.comp (ContinuousLinearMap.snd ℝ X A))
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  let h : X×X→ℝ := (Real.log ∘ k) ∘ T
  let r := fun x : X=>Real.log (stdDensity x)
  have hRead : ∀z : S,Q z=rawRead b z := fun _=>rfl
  have eq : (fun z=>Real.log (raw k b z/rdens P R 0 z))=
      (fun z=>h (Q z)+r z.1+J z.1) := by
    funext z
    have hD : 0<density P 1 z.1 := (gaussian_density_contDiff_pos P zero_lt_one).2 _
    have hL := hp (WithLp.toLp 2 (rawRead b z))
    have hS₁ := stdDensity_pos z.1
    have hS₂ := stdDensity_pos z.2
    have hZero : rdens P R 0 z=density P 1 z.1*stdDensity z.2 := by
      simp [rdens,ref]
    rw [hZero]
    change Real.log ((stdDensity z.1*stdDensity z.2*k (WithLp.toLp 2 (rawRead b z)))/
      (density P 1 z.1*stdDensity z.2))=_
    have hFrac : (stdDensity z.1*stdDensity z.2*k (WithLp.toLp 2 (rawRead b z)))/
        (density P 1 z.1*stdDensity z.2)=
      (stdDensity z.1*k (WithLp.toLp 2 (rawRead b z)))/density P 1 z.1 := by
      field_simp [hD.ne',hS₂.ne']
    rw [hFrac,Real.log_div (mul_pos hS₁ hL).ne' hD.ne',Real.log_mul hS₁.ne' hL.ne']
    change Real.log (stdDensity z.1)+Real.log (k (WithLp.toLp 2 (rawRead b z)))-
      Real.log (density P 1 z.1)=Real.log (k (WithLp.toLp 2 (Q z)))+
        Real.log (stdDensity z.1)+(-Real.log (density P 1 z.1))
    rw [hRead]
    ring
  have hh : DifferentiableAt ℝ h (Q y) :=
    ((hk.log (fun z=>(hp z).ne')).differentiable (by norm_num) _).comp _
      T.differentiableAt
  have hr : DifferentiableAt ℝ r y.1 :=
    (stdDensity_contDiff.log (fun z=>(stdDensity_pos z).ne')).differentiable (by norm_num) _
  have hJ : DifferentiableAt ℝ J y.1 :=
    ((logDensity_contDiff P (show 0<(1:ℝ) from zero_lt_one) 1).differentiable (by norm_num) _).neg
  let L := ContinuousLinearMap.fst ℝ X A
  have h₁ : HasFDerivAt (fun z : S=>h (Q z)) ((fderiv ℝ h (Q y)).comp Q) y :=
    hh.hasFDerivAt.comp y Q.hasFDerivAt
  have h₂ : HasFDerivAt (fun z : S=>r z.1) ((fderiv ℝ r y.1).comp L) y :=
    hr.hasFDerivAt.comp y L.hasFDerivAt
  have h₃ : HasFDerivAt (fun z : S=>J z.1) ((fderiv ℝ J y.1).comp L) y :=
    hJ.hasFDerivAt.comp y L.hasFDerivAt
  rw [eq]
  change (fderiv ℝ (((fun z : S => h (Q z)) + (fun z : S => r z.1)) + (fun z : S => J z.1)) y) (v,0) = _
  rw [((h₁.add h₂).add h₃).fderiv]
  have hQv : Q (v,0)=(v,0) := by simp [Q,ContinuousLinearMap.comp_apply]
  have hgrad : ⟪gradient J (rawRead b y).1,v⟫_ℝ=fderiv ℝ J (rawRead b y).1 v := by
    change (toDual ℝ X) (gradient J (rawRead b y).1) v=_
    rw [toDual_gradient]
  rw [score,inner_add_left,inner_sub_left,toDual_symm_apply,hgrad]
  simp only [add_apply,ContinuousLinearMap.comp_apply,hQv,hRead,ContinuousLinearMap.inl_apply]
  change fderiv ℝ h (rawRead b y) (v,0)+fderiv ℝ r y.1 v+fderiv ℝ J y.1 v=_
  rw [show fderiv ℝ r y.1 v=-⟪y.1,v⟫_ℝ from gauss_grad y.1 v]
  change fderiv ℝ h (rawRead b y) (v,0) + (-⟪y.1,v⟫_ℝ) + fderiv ℝ J y.1 v = fderiv ℝ h (rawRead b y) (v,0) - ⟪y.1,v⟫_ℝ + fderiv ℝ J y.1 v
  rw [sub_eq_add_neg]

end
end ColdStartV13.V0808InitialOldPositionRead

#assert_standard_axioms ColdStartV13.V0808InitialOldPositionRead.actual
#print axioms ColdStartV13.V0808InitialOldPositionRead.actual
