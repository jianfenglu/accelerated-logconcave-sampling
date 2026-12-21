import ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector
import ColdStartV13.VisitTerminalRoughSelectedFisher
import ColdStartV13.VisitTerminalGaussianScore
import ColdStartV13.VisitActualNativeMomentumEnergy

namespace ColdStartV13.VisitStackAuxiliaryBPSelectedSpatial
open ContinuousLinearMap InnerProductSpace MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (mid)
open ColdStartV13.VisitActualNativeMomentumEnergy (rawRead)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel form)
open ColdStartV13.VisitTerminalRoughSelectedFisher (score)
open scoped ContDiff Gradient RealInnerProductSpace
noncomputable section
variable {d m:ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => X×A

/-- The exact selected u in the original same-hi Fisher proof is
the true spatial derivative of the same raw relative likelihood.
No choice of a new k, no marginal-version substitution. -/
theorem actual (J : X→ℝ) (hJ : Differentiable ℝ J)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 1 k) (hkP : ∀z,0<k z)
    (b : Fin m→ℝ) (y : S) (v : X) :
    fderiv ℝ (rel J k b) y (v,0)=inner ℝ (score k J (rawRead b y)) v := by
  let R := (ContinuousLinearMap.fst ℝ X A).prod
    ((lift b).adjoint.comp (ContinuousLinearMap.snd ℝ X A))
  let P := ContinuousLinearMap.fst ℝ X A
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  let G := fun z:X=>Real.log (stdDensity z)
  let f := mid k
  have hG : Differentiable ℝ G :=
    (stdDensity_contDiff.log (fun z:X=>(stdDensity_pos z).ne')).differentiable (by norm_num)
  have hf : Differentiable ℝ f := ((hk.log (fun z=>(hkP z).ne')).comp L.contDiff).differentiable_one
  have hRel : rel J k b=(G ∘ ⇑P)+(J ∘ ⇑P)+(f ∘ ⇑R) := funext (form J k hkP b)
  rw [hRel,
    fderiv_add (((hG _).comp y P.differentiableAt).add ((hJ _).comp y P.differentiableAt))
      ((hf _).comp y R.differentiableAt),
    fderiv_add ((hG _).comp y P.differentiableAt) ((hJ _).comp y P.differentiableAt)]
  simp only [_root_.add_apply]
  rw [fderiv_comp y (hG _) P.differentiableAt,fderiv_comp y (hJ _) P.differentiableAt,
    fderiv_comp y (hf _) R.differentiableAt,P.fderiv,R.fderiv]
  have hP : P (v,0)=v := rfl
  have hR : R (v,0)=(v,0) := by
    apply Prod.ext
    · rfl
    · change (lift b).adjoint 0=0
      exact map_zero _
  simp only [ContinuousLinearMap.comp_apply,hP,hR]
  have hN := VisitTerminalGaussianScore.log_normal y.1 v
  change fderiv ℝ G (P y) v= -inner ℝ y.1 v at hN
  rw [hN,score,inner_add_left,inner_sub_left,toDual_symm_apply]
  have hg : inner ℝ (gradient J y.1) v=fderiv ℝ J y.1 v := toDual_symm_apply
  change -inner ℝ y.1 v+fderiv ℝ J y.1 v+
    fderiv ℝ (mid k) (rawRead b y) (v,0)=
    fderiv ℝ (mid k) (rawRead b y) (v,0)-inner ℝ y.1 v+inner ℝ (gradient J y.1) v
  rw [hg]
  ring

end
end ColdStartV13.VisitStackAuxiliaryBPSelectedSpatial
#print axioms ColdStartV13.VisitStackAuxiliaryBPSelectedSpatial.actual
