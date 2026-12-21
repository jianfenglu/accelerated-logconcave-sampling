import ColdStartV13.VisitImpulseLocalOriginJoint
import ColdStartV13.VisitCoefficientFreshPhysicalCenter
import ColdStartV13.VisitCoefficientActiveBudget
import ColdStartV13.VisitCoefficientRetainedRows
/-! The negligible opening endpoint on the actual coefficient-one
array law. Only W is refreshed; the active G and score stay native. -/
namespace ColdStartV13.VisitImpulseLocalClockOriginLaw
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientFreshRefresh
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientCanonicalSkew ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitCoefficientConcreteMatrices ColdStartV13.VisitCoefficientArbitraryOrbit
open ColdStartV13.VisitCoefficientActualEightPortWiring
open ColdStartV13.VisitImpulseLocalLeadingClock ColdStartV13.VisitImpulseLocalClockOriginDefect
open ColdStartV13.VisitShift ColdStartV13.VisitCoefficients ColdStartV13.LocalZeroGainBlock
open ColdStartV13.LocalResidualNodes ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GainSkewScalar
open scoped ENNReal ContDiff
noncomputable section

/-- The full coefficient-one native fibre sees an actually independent W
in the sole remaining opening term, and its precision/length are unchanged. -/
theorem actual (target:ℕ):
    ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (μ:Measure (V (Fin d))) [IsProbabilityMeasure μ] (x:V (Fin d))
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H)
    {s p:ℝ} (_hs:s∈Icc (0:ℝ) (1/16)) (_hp:10≤p),
    let l:=List.ofFn a.2
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j:=nodeSlot C i a
    let β:=gain p
    let e:=full β (localRetained ζ j s 1)
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    let xₐ:=center C.frame x i.val l
    (∫⁻ y,ENNReal.ofReal (‖defect C hr.1 hr.2 (xₐ y) (readBlock (noise j).castSucc y)‖^2) ∂law)
      ≤ENNReal.ofReal ((base C)⁻¹^target):=by
  obtain ⟨Amin,HA⟩:=VisitImpulseLocalClockOriginDefect.actual target
  refine ⟨Amin,?_⟩
  intro d C hA μ _ x i a ζ s p hs hp l hr j β e law xₐ
  let G:=fun y:ArraySpace (Total C.p C.H+1) d=>
    ENNReal.ofReal (‖defect C hr.1 hr.2 (xₐ y) (readBlock (noise j).castSucc y)‖^2)
  have hC:Continuous xₐ:=center_cont C.frame x i.val l
  have hG:Measurable G:=(((VisitImpulseLocalOriginJoint.joint_cont C hr.1 hr.2).comp
    (hC.prodMk (readBlock (d:=d) (noise j).castSucc).continuous)).norm.pow 2).measurable.ennreal_ofReal
  obtain ⟨hβ,hβp,hβ1⟩:=physical_gain hp
  have hβ2:(1/2:ℝ)≤β^2:=by
    rw [show β^2=p/(1+p) from hβp]
    apply (le_div_iff₀ (by linarith)).2
    linarith
  have he:mass e=β^2:=(local_path C.p1 ζ j hs (show (1:ℝ)∈Icc 0 1 by norm_num) hβ2).1
  have hF:=expectation μ hβ hβ1 e he (noise j).castSucc (zero_W ζ j s 1 β) G hG
  change (∫⁻ y,G y ∂law)≤_
  rw [hF]
  let K:=ENNReal.ofReal ((base C)⁻¹^target)
  apply (lintegral_mono (g:=fun _=>K) ?_).trans (by simp [K])
  intro y
  have eqc(w:V (Fin d)):xₐ (refresh (noise j).castSucc w y)=xₐ y:=
    refresh_center C.frame x i.val l j (slot_at C i a) w y
  have eqG(w:V (Fin d)):G (refresh (noise j).castSucc w y)=
      ENNReal.ofReal (‖defect C hr.1 hr.2 (xₐ y) w‖^2):=by
    unfold G
    rw [eqc,refresh_read]
  simp_rw [eqG]
  have hh:=HA C hA i a (xₐ y)
  have hI:= (memLp_two_iff_integrable_sq_norm hh.1.aestronglyMeasurable).mp hh.1
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun _=>sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal hh.2
end
end ColdStartV13.VisitImpulseLocalClockOriginLaw
#print axioms ColdStartV13.VisitImpulseLocalClockOriginLaw.actual

