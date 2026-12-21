import ColdStartV13.VisitImpulseLocalFibreObservedInputs
import ColdStartV13.VisitImpulseLocalFibreObservedAdapter
import ColdStartV13.VisitImpulseLocalSignedRemainderPrice
import ColdStartV13.VisitImpulseLocalRemainderReads
import ColdStartV13.VisitImpulseLocalFibreRemainderProducts
import ColdStartV13.VisitImpulseLocalOutputTableBill

/-! Pointwise conditional price for the signed true local-clock integrand.
The four energies use the exact same original full input law with θ=1.
Finiteness of actual rows is only needed on the fibres where Ω is finite. -/
namespace ColdStartV13.VisitImpulseLocalFibreObservedRemainder
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientSourceAddresses
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitTerminalSourceTable
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitImpulseLocalRawMoments ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitImpulseLocalLeadingClock ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitImpulseLocalSkewTest
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

set_option maxHeartbeats 500000 in
theorem actual (C:Data d) {t₀:ℝ} (ht₀:t₀∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (Λ:Measure (E×E)) [IsProbabilityMeasure Λ] (x:E)
    (hKL:klDiv (Λ.condKernel x) (stdGaussian E)≠⊤)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) {s p:ℝ}
    (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p)
    (hFin:rowCost C t₀ u (Λ.condKernel x) x ζ s p (prefixAddr C i a)<⊤)
    (hFout:rowCost C t₀ u (Λ.condKernel x) x ζ s p (output C i a)<⊤):
    let μ:=Λ.condKernel x
    let l:=List.ofFn a.2
    let r:=radius C.q i.val l
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j:=nodeSlot C i a
    let β:=gain p
    let e:=full β (retained C.p C.H ζ s)
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    let xₐ:=center C.frame x i.val l
    let w:=VisitImpulseFullArrayPair.pair (d:=d) j
    let g:=s*reduced C.p C.H ζ j
    let H:=normalizedRead (d:=d) β e
    let Z₀:=fun y=>z μ β (H y)
    let Zβ:=fun y=>g • Z₀ y
    let R:=fun y (q:Z)=>localResidual C.frame hr.1 hr.2 (u i a) (xₐ y,q)
    let V:=fun y=>velocity C (xₐ y) hr.1 hr.2 (w y)-
      skewScore C hr.1 hr.2 (xₐ y) (w y) (Zβ y)
    let Df:=fun y=>fderiv ℝ (out C r (xₐ y)) (clockRow C hr.1 hr.2 (xₐ y) false (u i a) (w y))
    let Δ:=fun y=>delta C hr.1 hr.2 (xₐ y) false (u i a) (w y) (V y)
    let F:=fun y=>inner ℝ (Zβ y)
      (fderiv ℝ (R y) (w y) (V y)-(1/2:ℝ) • Df y (Δ y))
    (∫⁻y,ENNReal.ofReal (‖Δ y‖^2) ∂law)<⊤ →
    ENNReal.ofReal |∫y,F y ∂law|≤
      (ENNReal.ofReal C.a*rowCost C t₀ u μ x ζ s p (prefixAddr C i a)+
        (∫⁻y,ENNReal.ofReal (‖R y (w y)‖^2) ∂law))+
      (ENNReal.ofReal C.a*rowCost C t₀ u μ x ζ s p (output C i a)+
        (∫⁻y,ENNReal.ofReal (‖Δ y‖^2) ∂law)):=by
  intro μ l r hr j β e law xₐ w g H Z₀ Zβ R V Df Δ F hVel
  let P:=fun y=>inner ℝ (Zβ y) (fderiv ℝ (R y) (w y) (V y))
  let A:=fun y=>g^2 • Q μ β (H y) (V y).2
  let D:=fun y=>g • (Df y).adjoint (Z₀ y)
  let RR:=fun y=>R y (w y)
  obtain ⟨hZ,hR,hV,hA,hS,hAeq,hDle⟩:=native_inputs C ht₀ u Λ x hKL i a ζ hs hp hFin
  change MemLp Zβ 2 law at hZ
  change MemLp RR 2 law at hR
  change MemLp V 2 law at hV
  change MemLp A 2 law at hA
  change (∫y,P y ∂law)= -(∫y,inner ℝ (A y) (RR y) ∂law) at hS
  change (∫⁻y,ENNReal.ofReal (‖A y‖^2) ∂law)≤
    ENNReal.ofReal C.a*rowCost C t₀ u μ x ζ s p (prefixAddr C i a) at hAeq
  change (∫⁻y,ENNReal.ofReal (‖D y‖^2) ∂law)≤
    ENNReal.ofReal C.a*rowCost C t₀ u μ x ζ s p (output C i a) at hDle
  let XW:Tape C→E×Z:=fun y=>(xₐ y,w y)
  have hX:Continuous XW:=
    (VisitCoefficientFreshPhysicalCenter.center_cont C.frame x i.val l).prodMk (pairLin (d:=d) j).continuous
  have hZc:Continuous Z₀:=((VisitCoefficientScoreMotion.z_C2 μ (physical_gain hp).2.2).continuous.comp H.continuous)
  have hPL:Integrable P law:=VisitImpulseLocalFibreRemainderProducts.derivative_pair C hr.1 hr.2
    (u i a) law XW hX.aestronglyMeasurable V hV Zβ hZ
  have hDf:Continuous Df:=VisitImpulseLocalFibreObservedAdapter.output C hr.1 hr.2 (u i a) XW hX
  have hDL:MemLp D 2 law:=VisitImpulseLocalFibreRemainderProducts.output_memLp law Df hDf Z₀ hZc g
    (hDle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFout))
  have hΔm:AEStronglyMeasurable Δ law:=VisitImpulseLocalFibreObservedAdapter.velocity C hr.1 hr.2 (u i a)
    law XW hX.aestronglyMeasurable V hV.aestronglyMeasurable
  have hΔL:MemLp Δ 2 law:=VisitImpulseLocalFibreRemainderProducts.finiteL2 hΔm hVel
  have hF(y:Tape C):F y=P y-(1/2:ℝ)*inner ℝ (D y) (Δ y):=
    VisitImpulseLocalFibreObservedAdapter.scalar_test g (Z₀ y)
      (fderiv ℝ (R y) (w y) (V y)) (Δ y) (Df y)
  simp_rw [hF]
  exact (VisitImpulseLocalSignedRemainderPrice.combine hPL hA hR hDL hΔL hS).trans
    (add_le_add (add_le_add hAeq le_rfl) (add_le_add hDle le_rfl))

end
end ColdStartV13.VisitImpulseLocalFibreObservedRemainder
#print axioms ColdStartV13.VisitImpulseLocalFibreObservedRemainder.actual
