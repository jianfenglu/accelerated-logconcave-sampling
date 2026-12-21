import ColdStartV13.VisitImpulseNativeFullLog
import ColdStartV13.VisitImpulseNativeLagBill
import Mathlib.MeasureTheory.Function.L2Space

namespace ColdStartV13.VisitImpulseNativeLagL2
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitImpulseFullArrayPair ColdStartV13.VisitImpulseNativeNonzeroAdjoint
open ColdStartV13.VisitImpulseNativeLagBill ColdStartV13.VisitImpulseNativeFullLog
open ColdStartV13.VisitImpulseJointLagContinuity ColdStartV13.VisitImpulseCompactLagMeas
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- Convert the very same original lag-row square price into the
L² covector needed for cutoff integrability. Only finiteness of the
already present lag row is used. No extra quantitative radius loss. -/
theorem actual (C : Data d) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hp : 10≤p)
    (hFin : VisitCoefficientLocalEndpoint.energy C u i a false .lag Λ ζ 1 s x p≠⊤) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let μ := Λ.condKernel x
    let L := (sourceRetainedJoint μ (axis β e) β).fst
    let H := fun y=>
      let Θ := fun z=>phi0 C.frame hr.1 hr.2 (u i a) (center C.frame x i.val l y,z)
      hhatCLM Θ (pA μ β e j y) (pair j y)
    let E := (prodContinuousLinearEquiv 2 ℝ X X)
    MemLp (fun y=> r⁻¹ • (H y).comp E.toContinuousLinearMap) 2 L ∧
      MemLp H 2 L := by
  intro l r hr j β e μ L H E
  let R := fun y : Tape C=>(center C.frame x i.val l y,pair j y)
  let S := fun y : Tape C=>z μ β (normalizedRead β e y)
  let I : Tape C→L[ℝ](Tape C→L[ℝ]ℝ) := innerSL ℝ
  let P : (Tape C→L[ℝ]ℝ)→L[ℝ](B→L[ℝ]ℝ) :=
    (ContinuousLinearMap.compL ℝ B (Tape C) ℝ).flip (putPair j)
  have hβ : β^2<1 := (physical_gain hp).2.2
  have hR : Continuous R := (center_cont C.frame x i.val l).prodMk
    ((readBlock (noise j).castSucc).continuous.prodMk (readBlock (active j).castSucc).continuous)
  have hS : Continuous S := (z_C1 μ hβ).continuous.comp (normalizedRead β e).continuous
  have hP : Continuous (pA μ β e j) := P.continuous.comp (I.continuous.comp ((lift e).continuous.comp hS))
  obtain ⟨k,hk,hLip⟩ := scheduled_correction C hr.1 hr.2 (u i a)
  have hH : Continuous H := native_hhat_continuous C.frame hr.1 hr.2 (u i a) hk hLip
    (fun t ht _=>scheduled_force_two C t ht) R hR (pA μ β e j) hP
  let G := fun y=> r⁻¹ • (H y).comp E.toContinuousLinearMap
  have hGE : Continuous (fun y=>(H y).comp E.toContinuousLinearMap) :=
    hH.clm_comp continuous_const
  have hG : Continuous G := by
    change Continuous (fun y=>r⁻¹ • (H y).comp E.toContinuousLinearMap)
    exact hGE.const_smul (r⁻¹)
  have he : localRetained ζ j s 1=retained C.p C.H ζ s := by
    funext k
    simp [localRetained]
  have hb : (∫⁻ y,ENNReal.ofReal (‖G y‖^2) ∂L) ≤
      VisitCoefficientLocalEndpoint.energy C u i a false .lag Λ ζ 1 s x p := by
    have h := VisitImpulseNativeLagBill.native_energy C u Λ x i a ζ (s:=s) hp
    change (∫⁻ y,ENNReal.ofReal (‖r⁻¹ •
      ((hhatCLM (fun z=>phi0 C.frame hr.1 hr.2 (u i a) (center C.frame x i.val l y,z))
        (pA μ β (full β (localRetained ζ j s 1)) j y) (pair j y)).comp E.toContinuousLinearMap)‖^2)
      ∂(sourceRetainedJoint μ (axis β (full β (localRetained ζ j s 1))) β).fst)≤_ at h
    rw [he] at h
    exact h
  have h₂ : MemLp G 2 L := by
    apply (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).2
    refine ⟨hG.aestronglyMeasurable.norm.pow 2, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    have hEq (y : Tape C) : ‖‖G y‖^2‖=‖G y‖^2 := Real.norm_of_nonneg (sq_nonneg _)
    rw [show (fun y=>ENNReal.ofReal ‖‖G y‖^2‖)=(fun y=>ENNReal.ofReal (‖G y‖^2)) from
      funext (fun y=>congrArg ENNReal.ofReal (hEq y))]
    exact hb.trans_lt (lt_top_iff_ne_top.mpr hFin)
  let T : ((WithLp 2 B)→L[ℝ]ℝ)→L[ℝ](B→L[ℝ]ℝ) :=
    (ContinuousLinearMap.compL ℝ B (WithLp 2 B) ℝ).flip E.symm.toContinuousLinearMap
  have heq : H=fun y=>r • T (G y) := by
    funext y
    apply ContinuousLinearMap.ext
    intro b
    change H y b=r*(r⁻¹*(H y (E (E.symm b))))
    rw [E.apply_symm_apply,←mul_assoc,mul_inv_cancel₀ hr.1.ne',one_mul]
  refine ⟨h₂,?_⟩
  rw [heq]
  exact (T.comp_memLp' h₂).const_smul r

end
end ColdStartV13.VisitImpulseNativeLagL2
#print axioms ColdStartV13.VisitImpulseNativeLagL2.actual
