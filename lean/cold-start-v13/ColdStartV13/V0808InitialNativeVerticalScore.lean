import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitInitialReferencePDE
import ColdStartV13.VisitAmbientGainPDE
import ColdStartV13.V0808InitialRawPhase
import ColdStartV13.V0808ZeroClockProduct

/-! Exact original initial vertical log action. The untouched Gaussian
array cancels in the actual ratio, leaving the very normalized chosen-k
momentum used in the physical three-read and not a new score version. -/
namespace ColdStartV13.V0808InitialNativeVerticalScore
open MeasureTheory ProbabilityTheory WithLp InnerProductSpace
open scoped RealInnerProductSpace BigOperators
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift lift_apply adjoint_apply_coord)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.VisitAmbientGainPDE (raw mid input_spatial raw_jets log_std_fderiv)
open ColdStartV13.VisitInitialReferencePDE (rdens)
open ColdStartV13.VisitNativeTranslatedReference (ref reference_density)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos stdDensity_contDiff)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.V0808ZeroClockProduct (momentum)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

private theorem raw_read_dir (b : Fin n → ℝ) (j : Fin n) (w : X) :
    (lift b).adjoint (lift (basis j) w) = b j • w := by
  ext i
  rw [adjoint_apply_coord]
  simp only [lift_apply,basis,ite_mul,one_mul,zero_mul,mul_ite,mul_zero]
  change (∑ r,if r=j then b r*w i else 0)=b j*w i
  simp

theorem reference_zero (P : Measure X) [IsProbabilityMeasure P] (R : X→L[ℝ]A)
    (y : S) (w : A) :
    fderiv ℝ (Real.log ∘ rdens P R 0) y (0,w)=-inner ℝ y.2 w := by
  let H := fun x : X=>Real.log (density P (1-0^2) x)
  let G := fun a : A=>Real.log (stdDensity a)
  have hP := gaussian_density_contDiff_pos P (show (0:ℝ)<1-0^2 by norm_num)
  have hG : Differentiable ℝ G :=
    (((stdDensity_contDiff (E:=A)).log (fun z=>(stdDensity_pos z).ne')).differentiable (by norm_num))
  have hH : Differentiable ℝ H :=
    ((hP.1.log (fun z=>(hP.2 z).ne')).differentiable (by norm_num))
  have he : (Real.log ∘ rdens P R 0) = (fun v : S=>H v.1+G v.2) := by
    funext v
    change Real.log (rdens P R 0 v)=_
    unfold rdens ref
    simp only [zero_smul,zero_apply,add_zero]
    exact Real.log_mul (hP.2 v.1).ne' (stdDensity_pos v.2).ne'
  let F : S→L[ℝ]X := ContinuousLinearMap.fst ℝ X A
  let T : S→L[ℝ]A := ContinuousLinearMap.snd ℝ X A
  have h := (((hH y.1).hasFDerivAt.comp y F.hasFDerivAt).add
    ((hG y.2).hasFDerivAt.comp y T.hasFDerivAt)).fderiv
  change fderiv ℝ (fun v : S=>H v.1+G v.2) y=
    (fderiv ℝ H y.1).comp F+(fderiv ℝ G y.2).comp T at h
  rw [he,h]
  change (fderiv ℝ H y.1) 0+(fderiv ℝ G y.2) w=_
  rw [map_zero,zero_add]
  exact log_std_fderiv y.2 w

theorem actual (P : Measure X) [IsProbabilityMeasure P]
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
    {β : ℝ} (hβ : 0<β) (b : Fin n→ℝ) (j : Fin n) {s : ℝ}
    (hs : β*b j=s) (y : S) (w : X) :
    let R := lift (d:=d) (basis j)
    fderiv ℝ (fun z=>Real.log (raw k b z/rdens P R 0 z)) y (0,R w)=
      s*inner ℝ (momentum k β (rawRead b y)) w := by
  intro R
  obtain ⟨x,a⟩ := y
  let Y := fun z : X=>mid k (x,z)
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  have hS : ContDiff ℝ 2 (mid k) := (hk.log (fun z=>(hkP z).ne')).comp T.contDiff
  have hY : Differentiable ℝ Y :=
    (hS.differentiable (by norm_num)).comp
      ((contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun z : X=>(x,z))).differentiable_one)
  have hDY := ((hY ((lift b).adjoint a)).hasFDerivAt.comp a (lift b).adjoint.hasFDerivAt).fderiv
  change fderiv ℝ (fun a' : A=>mid k (x,(lift b).adjoint a')) a =
    (fderiv ℝ Y ((lift b).adjoint a)).comp (lift b).adjoint at hDY
  let D := fderiv ℝ Y ((lift b).adjoint a)
  have hraw := input_spatial k hk hkP b x a (R w)
  rw [hDY] at hraw
  change fderiv ℝ (Real.log ∘ raw k b) (x,a) (0,R w)=D ((lift b).adjoint (R w))-inner ℝ a (R w) at hraw
  have hr : (lift b).adjoint (R w)=b j • w := raw_read_dir b j w
  rw [hr,map_smul,smul_eq_mul] at hraw
  obtain ⟨hf,hfP⟩ := raw_jets k hk hkP b
  obtain ⟨_,hq,hqP⟩ := reference_density P
    (show (0:ℝ)<1-0^2 by norm_num) ((0:ℝ) • R.adjoint)
  have he : (fun z=>Real.log (raw k b z/rdens P R 0 z)) =
      (fun z=>Real.log (raw k b z)-Real.log (rdens P R 0 z)) :=
    funext (fun z=>Real.log_div (hfP z).ne' (hqP z).ne')
  have hd := ((((hf.log (fun z=>(hfP z).ne')).differentiable (by norm_num) (x,a)).hasFDerivAt).sub
    ((hq.log (fun z=>(hqP z).ne')).differentiable (by norm_num) (x,a)).hasFDerivAt).fderiv
  rw [he]
  change fderiv ℝ ((fun z=>Real.log (raw k b z))-(fun z=>Real.log (rdens P R 0 z))) (x,a) (0,R w)=_
  change fderiv ℝ ((fun z : S=>Real.log (raw k b z))-(fun z : S=>Real.log (rdens P R 0 z))) (x,a) = _ at hd
  rw [hd]
  change fderiv ℝ (Real.log ∘ raw k b) (x,a) (0,R w)-
    fderiv ℝ (Real.log ∘ rdens P R 0) (x,a) (0,R w)=_
  rw [hraw,reference_zero,sub_neg_eq_add,sub_add_cancel]
  have hz : inner ℝ (momentum k β (rawRead b (x,a))) w=β⁻¹*D w := by
    change (toDual ℝ X (momentum k β (rawRead b (x,a)))) w=_
    rw [momentum,(toDual ℝ X).apply_symm_apply] ; rfl
  rw [hz,←hs]
  field_simp [hβ.ne']

end
end ColdStartV13.V0808InitialNativeVerticalScore

#assert_standard_axioms ColdStartV13.V0808InitialNativeVerticalScore.reference_zero
#assert_standard_axioms ColdStartV13.V0808InitialNativeVerticalScore.actual
#print axioms ColdStartV13.V0808InitialNativeVerticalScore.reference_zero
#print axioms ColdStartV13.V0808InitialNativeVerticalScore.actual
