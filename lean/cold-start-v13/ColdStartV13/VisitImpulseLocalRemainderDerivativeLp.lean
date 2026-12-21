import ColdStartV13.VisitImpulseLocalRemainderDerivative
import ColdStartV13.VisitImpulseTestIntegrability

/-! A square integrable physical pair direction stays square integrable
after the bounded derivative of the original fitted local residual. -/
namespace ColdStartV13.VisitImpulseLocalRemainderDerivativeLp
open MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitImpulseLocalRemainderDerivative ColdStartV13.VisitImpulseTestIntegrability
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

theorem actual {A:Type*} [MeasurableSpace A] {ρ:Measure A}
    (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (t:ℝ)
    (q:A→E×Z) (hq:AEStronglyMeasurable q ρ)
    (Y:A→Z) (hY:MemLp Y 2 ρ) :
    MemLp (fun y=>fderiv ℝ (fun z:Z=>localResidual C.frame hr hr1 t ((q y).1,z)) (q y).2 (Y y)) 2 ρ:=by
  let X:=(E×Z)×Z
  let P:A→X:=fun y=>(q y,Y y)
  let F₀:X→E:=fun a=>fderiv ℝ (fun z:Z=>localResidual C.frame hr hr1 t (a.1.1,z)) a.1.2 a.2
  let D:A→(Z→L[ℝ]E):=fun y=>fderiv ℝ (fun z:Z=>localResidual C.frame hr hr1 t ((q y).1,z)) (q y).2
  have hP:AEStronglyMeasurable P ρ:=hq.prodMk hY.aestronglyMeasurable
  have hF₀:Continuous F₀:=VisitImpulseLocalRemainderDerivative.continuous C hr hr1 t
  have hF:AEStronglyMeasurable (F₀ ∘ P) ρ:=hF₀.comp_aestronglyMeasurable hP
  obtain ⟨L,hL⟩:=bound C hr hr1 t
  have hM:AEStronglyMeasurable (fun y=>D y (Y y)) ρ:=hF
  have hN:MemLp (fun y=>‖Y y‖) 2 ρ:=hY.norm
  have hS:MemLp (fun y=>(L:ℝ)*‖Y y‖) 2 ρ:=hN.const_smul (L:ℝ)
  change MemLp (fun y=>D y (Y y)) 2 ρ
  refine hS.mono hM (ae_of_all _ fun y=>?_ )
  rw [Real.norm_of_nonneg (by positivity)]
  exact ((D y).le_opNorm (Y y)).trans
    (mul_le_mul_of_nonneg_right (hL (q y).1 (q y).2) (norm_nonneg _))

end
end ColdStartV13.VisitImpulseLocalRemainderDerivativeLp
#print axioms ColdStartV13.VisitImpulseLocalRemainderDerivativeLp.actual
