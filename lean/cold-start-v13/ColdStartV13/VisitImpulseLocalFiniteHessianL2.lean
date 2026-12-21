import ColdStartV13.VisitImpulseLocalDerivativeIntegrability
import ColdStartV13.VisitImpulseLocalInputTableBill
import ColdStartV13.VisitImpulseLocalInputSquareTransfer

/-! Both original input-side L² readouts from the same finite native
prefix Hessian row: ordinary Q columns and the actual g²Q V_G. -/
namespace ColdStartV13.VisitImpulseLocalFiniteHessianL2
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientSourceAddresses
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientNativeLawCost
open ColdStartV13.VisitTerminalSourceTable ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitImpulseLocalDerivativeIntegrability ColdStartV13.VisitImpulseLocalInputTableBill
open ColdStartV13.VisitImpulseLocalInputSquareTransfer ColdStartV13.ComparisonPhysicalDraws
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)

theorem columns (C:Data d) {t:ℝ} (ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (μ:Measure E) [IsProbabilityMeasure μ] (x:E) (i:Root C.p) (a:Prefix C.p C.H)
    (ζ:Reduction C.p C.H) {s p:ℝ} (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p)
    (hFin:rowCost C t u μ x ζ s p (prefixAddr C i a)<⊤) :
    let β:=gain p
    let e:=full β (retained C.p C.H ζ s)
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    ∀v:E,MemLp (fun y=>Q μ β (normalizedRead β e y) v) 2 law :=by
  intro β e law
  let l:=List.ofFn a.2
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let xₐ:=center (H:=C.H) C.frame x i.val l
  let Y:=ArraySpace (Total C.p C.H+1) d
  let H:Y→L[ℝ]E:=normalizedRead β e
  let Q₀:E→(E→L[ℝ]E):=Q μ β
  let S:Y→(E→L[ℝ]E):=Q₀ ∘ H
  have hQ₀:Continuous Q₀:=(Q_two μ (physical_gain hp).2.2).continuous
  have hS:Continuous S:=hQ₀.comp H.continuous
  have hM(v:E):Measurable (fun y=>S y v):=(hS.clm_apply
    (continuous_const : Continuous (fun _ : Y=>v))).measurable
  exact VisitImpulseLocalDerivativeIntegrability.columns C hr.1 hr.2 law xₐ S hM
    ((prefix_columns C ht u μ x i a ζ hs hp).trans_lt hFin)

theorem tested (C:Data d) {t:ℝ} (ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (μ:Measure E) [IsProbabilityMeasure μ] (x:E) (i:Root C.p) (a:Prefix C.p C.H)
    (ζ:Reduction C.p C.H) {s p:ℝ} (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p)
    (hFin:rowCost C t u μ x ζ s p (prefixAddr C i a)<⊤) :
    let l:=List.ofFn a.2
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j:=nodeSlot C i a
    let β:=gain p
    let e:=full β (retained C.p C.H ζ s)
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    let xₐ:=center C.frame x i.val l
    let W:=readBlock (d:=d) (noise j).castSucc
    let g:=s*reduced C.p C.H ζ j
    MemLp (fun y=>g^2 • Q μ β (normalizedRead β e y)
      ((1/2:ℝ) • driftV C (xₐ y) hr.1 hr.2 (W y))) 2 law :=by
  intro l hr j β e law xₐ W g
  let Y:=ArraySpace (Total C.p C.H+1) d
  let H:Y→L[ℝ]E:=normalizedRead β e
  let Q₀:E→(E→L[ℝ]E):=Q μ β
  let S:Y→(E→L[ℝ]E):=Q₀ ∘ H
  let XW:Y→E×E:=fun y=>(xₐ y,W y)
  let V₀:E×E→E:=fun q=>(1/2:ℝ) • driftV C q.1 hr.1 hr.2 q.2
  let Vg:Y→E:=V₀ ∘ XW
  let A:Y→E:=fun y=>g^2 • S y (Vg y)
  have hQ₀:Continuous Q₀:=(Q_two μ (physical_gain hp).2.2).continuous
  have hS:Continuous S:=hQ₀.comp H.continuous
  have hx:Continuous xₐ:=center_cont C.frame x i.val l
  have hXW:Continuous XW:=hx.prodMk W.continuous
  have hV₀:Continuous V₀:=vg_cont C hr.1 hr.2
  have hVg:Continuous Vg:=hV₀.comp hXW
  have hA:Continuous A:=(hS.clm_apply hVg).const_smul (g^2)
  have hN:(∫⁻y,ENNReal.ofReal (‖A y‖^2) ∂law)<⊤ :=
    (VisitImpulseLocalInputTableBill.actual C ht u μ x i a ζ hs hp).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFin)
  change MemLp A 2 law
  exact (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).2
    ⟨(hA.norm.pow 2).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _
      (fun _=>sq_nonneg _))).mpr hN⟩

end
end ColdStartV13.VisitImpulseLocalFiniteHessianL2
#print axioms ColdStartV13.VisitImpulseLocalFiniteHessianL2.columns
#print axioms ColdStartV13.VisitImpulseLocalFiniteHessianL2.tested
