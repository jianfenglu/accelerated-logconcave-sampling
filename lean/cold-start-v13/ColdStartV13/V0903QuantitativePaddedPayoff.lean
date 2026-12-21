import ColdStartV13.V0903QuantitativePaddedKL
import ColdStartV13.V0903QuantitativeArray

/-! The first KL charge is exactly the squared vector E used in the
selected all-branch Ω theorem, not a new residual-energy assumption. -/
namespace ColdStartV13.V0903QuantitativePaddedPayoff
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace WithLp
open VisitArrayConditioning (Space ArraySpace)
open VisitNativeAncestralDensity (State)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitJointPhaseWhite (Joint)
open VisitSparePhysical (precisionGain)
open VisitStackAuxiliaryBPAmbientScore (rel)
open VisitComplementDensity (stdDensity)
open V0903QuantitativeResidual (array)
open scoped ENNReal
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (m+1) d
local notation "S" => State d (m+1)

theorem score (g : S→ℝ) (cg : ContDiff ℝ 2 g) (pg : ∀z,0<g z) (V : X→ℝ)
    (dv : Differentiable ℝ V) (k : Joint X→ℝ) (p : ℝ) (b : Fin (m+1)→ℝ) (C : S≃S) (z : S) :
    let Z:=observedMark k p b C z
    let u:=VisitTerminalComplementLift.lift (toLp 2 (fun j=>precisionGain p*b j)) Z
    fderiv ℝ (fun y=>log (g (z.1,y))+(1/2)*‖y‖^2) z.2-innerSL ℝ u=
      toDual ℝ A (V0903QuantitativeArray.E g V k p b C z) := by
  intro Z u
  let F:=fun y:A=>(z.1,y)
  let c:=((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ A
  have hc : 0<c := by dsimp [c];positivity
  have hd : HasFDerivAt F (inr ℝ X A) z.2 := (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hsource : (fun y=>log (g (z.1,y))+(1/2)*‖y‖^2)=fun y=>rel g V (F y)+(log c-V z.1) := by
    funext y
    change _=(log (g (z.1,y))+V z.1-log (c*exp (-‖y‖^2/2)))+(log c-V z.1)
    rw [log_mul hc.ne' (exp_pos _).ne',log_exp]
    ring
  have hderiv := (((VisitStackAuxiliaryBPAmbientScore.differentiable g cg pg V dv) z).hasFDerivAt.comp z.2 hd).fderiv
  rw [hsource,fderiv_add_const]
  change fderiv ℝ (rel g V ∘ F) z.2-innerSL ℝ u=_
  rw [hderiv,V0903QuantitativeArray.E,map_sub,array,LinearIsometryEquiv.apply_symm_apply]
  congr 1

theorem norm (g : S→ℝ) (cg : ContDiff ℝ 2 g) (pg : ∀z,0<g z) (V : X→ℝ)
    (dv : Differentiable ℝ V) (k : Joint X→ℝ) (p : ℝ) (b : Fin (m+1)→ℝ) (C : S≃S) (z : S) :
    ‖fderiv ℝ (fun y=>log (g (z.1,y))+(1/2)*‖y‖^2) z.2-
      innerSL ℝ (VisitTerminalComplementLift.lift (toLp 2 (fun j=>precisionGain p*b j)) (observedMark k p b C z))‖=
      ‖V0903QuantitativeArray.E g V k p b C z‖ := by
  rw [score g cg pg V dv k p b C z,LinearIsometryEquiv.norm_map]
end
end ColdStartV13.V0903QuantitativePaddedPayoff
#assert_standard_axioms ColdStartV13.V0903QuantitativePaddedPayoff.score
#assert_standard_axioms ColdStartV13.V0903QuantitativePaddedPayoff.norm
