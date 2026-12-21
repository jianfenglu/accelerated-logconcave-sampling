import ColdStartV13.VisitImpulseLocalNativeSkewTransfer
import ColdStartV13.VisitImpulseLocalRemainderDerivativeLp
import ColdStartV13.VisitImpulseFullArrayEntryBound
import ColdStartV13.VisitImpulseTestIntegrability

/-! Discharge the concrete three integrability products for the original
full-array weighted skew test from the actual component L² bounds.
All fields stay on their original input array. -/
namespace ColdStartV13.VisitImpulseLocalCutoffProducts
open MeasureTheory Set InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitImpulseLocalSkewTest ColdStartV13.VisitImpulseFullArrayCurrent
open ColdStartV13.VisitImpulseFullArrayEntryBound ColdStartV13.VisitImpulseNativeDeltaCurrent
open ColdStartV13.VisitImpulseLocalRemainderDerivative ColdStartV13.VisitImpulseTestIntegrability
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E
local notation "I"=>Bool×Fin d

set_option maxHeartbeats 350000 in
theorem actual (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) {t:ℝ} (ht:t∈Icc (0:ℝ) 1)
    (x:E) (i:Clock C.p) (l:List (Clock C.p)) (j:Fin (size C.p C.H))
    (hj:((physicalWeights C.p C.H).get j).1=nodePath i l)
    (μ:Measure E) [IsProbabilityMeasure μ] {β:ℝ} (hβ:β^2<1)
    (ζ:Reduction C.p C.H) (s:ℝ) (ρ:Measure (VisitImpulseLocalSkewTest.Tape C)) [IsFiniteMeasure ρ]
    (V:VisitImpulseLocalSkewTest.Tape C→Z) (hV:MemLp V 2 ρ) :
    let e:=full β (localRetained ζ j s 1)
    let g:=s*reduced C.p C.H ζ j
    let F:=test C hr hr1 t x i l j μ β ζ s
    let K:=field C hr hr1 x i l j
    let xₐ:=center C.frame x i l
    let w:=VisitImpulseFullArrayPair.pair (d:=d) j
    let H:=fun y=>normalizedRead β e y
    let Zβ:=fun y=>g • z μ β (H y)
    let R:=fun y (q:Z)=>localResidual C.frame hr hr1 t (xₐ y,q)
    let A:=fun y=>g^2 • Q μ β (H y) (V y).2
    let P:=fun y=>inner ℝ (Zβ y) (fderiv ℝ (R y) (w y) (V y))
    let S:=fun y=>inner ℝ (A y) (R y (w y))
    MemLp Zβ 2 ρ → MemLp (fun y=>R y (w y)) 2 ρ → MemLp A 2 ρ →
    (∀ a:I,MemLp (fun y=>Q μ β (H y) (pairBasis a).2) 2 ρ) →
      Integrable P ρ ∧ Integrable S ρ ∧
        (∀ a b,Integrable (fun y=>fderiv ℝ F y (basis C j a)*K a b y) ρ) :=by
  intro e g F K xₐ w H Zβ R A P S hZ hR hA hQ
  let J:VisitImpulseLocalSkewTest.Tape C→L[ℝ]Z:=pairLin j
  have hx:Continuous xₐ:=center_cont C.frame x i l
  have hw:Continuous w:=J.continuous
  let q₀:VisitImpulseLocalSkewTest.Tape C→E×Z:=fun y=>(xₐ y,w y)
  have hX:Continuous q₀:=hx.prodMk hw
  have hX₀:AEStronglyMeasurable q₀ ρ:=hX.aestronglyMeasurable
  have hD (Y:VisitImpulseLocalSkewTest.Tape C→Z) (hY:MemLp Y 2 ρ) :
      MemLp (fun y=>fderiv ℝ (R y) (w y) (Y y)) 2 ρ:=
    VisitImpulseLocalRemainderDerivativeLp.actual C hr hr1 t q₀ hX₀ Y hY
  refine ⟨pair hZ (hD V hV),pair hA hR,?_⟩
  intro a b
  let v:=pairBasis a
  let p:=fun y=>inner ℝ (Zβ y) (fderiv ℝ (R y) (w y) v)
  let q:=fun y=>inner ℝ (g^2 • Q μ β (H y) v.2) (R y (w y))
  have hp:Integrable p ρ:=pair hZ (hD (fun _=>v) (memLp_const v))
  have hq:Integrable q ρ:=pair ((hQ a).const_smul (g^2)) hR
  have hEq:(fun y=>fderiv ℝ F y (basis C j a))=p+q:=by
    funext y
    exact directional C hr hr1 ht x i l j hj μ hβ ζ s y v
  have hI:Integrable (fun y=>fderiv ℝ F y (basis C j a)) ρ:=hEq.symm ▸ hp.add hq
  exact mul_integrable C hr hr1 x i l j a b hI

end
end ColdStartV13.VisitImpulseLocalCutoffProducts
#print axioms ColdStartV13.VisitImpulseLocalCutoffProducts.actual
