import ColdStartV13.VisitImpulseLocalNativeCutoffL2
import ColdStartV13.VisitImpulseLocalCutoffProducts

/-! Signed skew transfer on the exact physical coefficient-one native
law for the original local clock, at every fibre with finite selected
input price. All three cutoff products have been discharged by the
actual source KL, remainder and physical Hessian bounds. -/
namespace ColdStartV13.VisitImpulseLocalNativeSkewCancellation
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
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

set_option maxHeartbeats 400000 in
theorem actual (C:Data d) {t₀:ℝ} (ht₀:t₀∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (μ:Measure E) [IsProbabilityMeasure μ] (hKL:klDiv μ (stdGaussian E)≠⊤)
    (x:E) (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) {s p:ℝ}
    (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p)
    (hFin:rowCost C t₀ u μ x ζ s p (prefixAddr C i a)<⊤) :
    let l:=List.ofFn a.2
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j:=nodeSlot C i a
    let β:=gain p
    let e:=full β (localRetained ζ j s 1)
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    let xₐ:=center C.frame x i.val l
    let w:=VisitImpulseFullArrayPair.pair (d:=d) j
    let H:=normalizedRead (d:=d) β e
    let g:=s*reduced C.p C.H ζ j
    let Zβ:=fun y=>g • z μ β (H y)
    let R:=fun y (q:Z)=>localResidual C.frame hr.1 hr.2 (u i a) (xₐ y,q)
    let V:=fun y=>velocity C (xₐ y) hr.1 hr.2 (w y)-
      skewScore C hr.1 hr.2 (xₐ y) (w y) (Zβ y)
    let P:=fun y=>inner ℝ (Zβ y) (fderiv ℝ (R y) (w y) (V y))
    let S:=fun y=>inner ℝ (g^2 • Q μ β (H y) (V y).2) (R y (w y))
    (∫y,P y ∂law)= -(∫y,S y ∂law):=by
  intro l hr j β e law xₐ w H g Zβ R V P S
  obtain ⟨hb,hβp,hβ⟩:=physical_gain hp
  have hβ2:(1/2:ℝ)≤β^2:=by
    rw [show β^2=p/(1+p) from hβp]
    apply (le_div_iff₀ (by linarith only [hp])).2
    linarith only [hp]
  have he:mass e=β^2:=(local_path C.p1 ζ j hs (show (1:ℝ)∈Icc 0 1 by norm_num) hβ2).1
  let : IsProbabilityMeasure law:=VisitImpulseLocalRawMoments.probability μ β e
  obtain ⟨hZ,hR,hV,hA,hQ⟩:=VisitImpulseLocalNativeCutoffL2.actual C ht₀ u μ hKL x i a ζ hs hp hFin
  obtain ⟨hP,hS,hM⟩:=VisitImpulseLocalCutoffProducts.actual C hr.1 hr.2 (u i a).2
    x i.val l j (slot_at C i a) μ hβ ζ s law V hV hZ hR hA
    (fun b=>hQ (VisitImpulseNativeDeltaCurrent.pairBasis b).2)
  exact VisitImpulseLocalNativeSkewTransfer.actual C hr.1 hr.2 (u i a).2
    x i.val l j (slot_at C i a) μ hb hβ ζ s he hP hS hM

end
end ColdStartV13.VisitImpulseLocalNativeSkewCancellation
#print axioms ColdStartV13.VisitImpulseLocalNativeSkewCancellation.actual
