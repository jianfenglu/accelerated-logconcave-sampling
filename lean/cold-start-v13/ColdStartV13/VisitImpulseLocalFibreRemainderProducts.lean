import ColdStartV13.VisitImpulseLocalClockRawFields
import ColdStartV13.VisitImpulseLocalRemainderDerivativeLp

/-! Integrability of the native tested products at one clock. The
outer context retains the actual chart, score, and finite genuine
visible energy bounds. Only the formal product typing is factored. -/
namespace ColdStartV13.VisitImpulseLocalFibreRemainderProducts
open MeasureTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitImpulseLocalLeadingClock
open ColdStartV13.LocalResidualNodes
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E
local notation "T"=>ℝ×(E×Z)

theorem finiteL2 {X:Type*} [MeasurableSpace X] {ρ:Measure X} {D:X→E}
    (hD:AEStronglyMeasurable D ρ) (hf:(∫⁻y,ENNReal.ofReal (‖D y‖^2) ∂ρ)<⊤) : MemLp D 2 ρ:=
  (memLp_two_iff_integrable_sq_norm hD).2
    ⟨hD.norm.pow 2,(hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _=>sq_nonneg _))).mpr hf⟩

theorem output_memLp {X:Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (ρ:Measure X) (P:X→(E→L[ℝ]E)) (hP:Continuous P) (S:X→E) (hS:Continuous S) (g:ℝ) :
    let D:=fun y=>g • (P y).adjoint (S y)
    (∫⁻y,ENNReal.ofReal (‖D y‖^2) ∂ρ)<⊤ → MemLp D 2 ρ :=by
  intro D hDlt
  let adj: (E→L[ℝ]E)≃ₗᵢ[ℝ](E→L[ℝ]E):=ContinuousLinearMap.adjoint
  let A:X→(E→L[ℝ]E):=fun y=>adj (P y)
  have hA:Continuous A:=adj.continuous.comp hP
  have hDc:Continuous D:=(hA.clm_apply hS).const_smul g
  exact finiteL2 hDc.aestronglyMeasurable hDlt

theorem derivative_pair {X:Type*} [MeasurableSpace X]
    (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (t:ℝ) (ρ:Measure X)
    (XW:X→E×Z) (hX:AEStronglyMeasurable XW ρ)
    (J:X→Z) (hJ:MemLp J 2 ρ) (S:X→E) (hS:MemLp S 2 ρ) :
    Integrable (fun y=>inner ℝ (S y)
      (fderiv ℝ (fun w:Z=>localResidual C.frame hr hr1 t ((XW y).1,w)) (XW y).2 (J y))) ρ :=by
  let D:X→E:=fun y=>fderiv ℝ (fun w:Z=>localResidual C.frame hr hr1 t ((XW y).1,w)) (XW y).2 (J y)
  have hD:MemLp D 2 ρ:=VisitImpulseLocalRemainderDerivativeLp.actual C hr hr1 t XW hX J hJ
  exact VisitImpulseTestIntegrability.pair hS hD

end
end ColdStartV13.VisitImpulseLocalFibreRemainderProducts
#print axioms ColdStartV13.VisitImpulseLocalFibreRemainderProducts.output_memLp
#print axioms ColdStartV13.VisitImpulseLocalFibreRemainderProducts.finiteL2
#print axioms ColdStartV13.VisitImpulseLocalFibreRemainderProducts.derivative_pair
