import ColdStartV13.VisitGaussianV0704Step86DecoderCenterRMS
import ColdStartV13.VisitGaussianV0704Step68ActualStoreCap
import ColdStartV13.VisitGaussianV0704Step78IntegrateDecoderMomentum

open private ColdStartV13.VisitGaussianV0704Step78IntegrateDecoderMomentum.sq_eq
  from ColdStartV13.VisitGaussianV0704Step78IntegrateDecoderMomentum
namespace ColdStartV13.VisitGaussianV0704Step106DecoderComparisonMoment
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeHistoryState
open ColdStartV13.VisitGaussianV0704Step66CenterMomentBranches (M)
open ColdStartV13.VisitGaussianV0704Step64StoreEnvelope
open ColdStartV13.VisitGaussianV0704Step70LiteralLeafPrice (grad grad_lip)
open ColdStartV13.VisitGaussianV0704Step86DecoderCenterRMS (exactCmp path)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitRMS (rms)
open MeasureTheory ProbabilityTheory Finset
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "γ" => stdGaussian E
local notation "μ" => Measure.prod γ (baseMeasure d)

/-- The moment in decoder TV pricing is that of the literal comparison
first leaf, with the analysis auxiliary momentum integrated out. It
comes from the simultaneous bound on all actual comparison entries. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : GenuineBank C B)
    (hmode₀ : ∀ y,C.U 0≤C.U y) (X : E) (t : ℕ) (g₁ g₂ : ℝ) :
    let ν := (μ).map (exactCmp C B X t g₁ g₂)
    MemLp (id : E→E) 2 ν ∧
    (∫ x,‖x‖^2 ∂ν)≤((C.q^4)⁻¹*(1+‖X‖+2*Real.sqrt (d:ℝ)))^2 := by
  intro ν
  let l := path C
  let i := firstRoot C.p
  let Y := exactCmp C B X t g₁ g₂
  have hlen : l.length=C.k/2-1 := List.length_replicate
  have hl : l.length<C.k/2 := by have := C.k16;omega
  have hi : i∈rootIndices C.p := by
    simp only [rootIndices,List.mem_filter,List.mem_finRange,decide_eq_true_eq,true_and]
    exact firstRoot_interior C.p1
  have hY : Measurable Y := VisitGaussianV0704Step83DecoderUniformCursor.measurable_center C B bank X i l hl t g₁ g₂
  have hFixed (P : E) : Integrable (fun w=>‖Y (P,w)‖^2) (baseMeasure d) ∧
      (∫ w,‖Y (P,w)‖^2 ∂baseMeasure d)≤
        ((C.q^4)⁻¹*((1+‖X‖+Real.sqrt (d:ℝ))+‖P‖))^2 := by
    obtain ⟨j,_,hLeaf⟩ := VisitGaussianV0704Step73PhysicalLeafOccurrence.fixed_leaf C B (grad C)
      X P t g₁ g₂ i hi l hlen
    have e : (fun w=>Y (P,w))=(fun w=>center (cmp C B (grad C) X P t g₁ g₂ j.val w)) :=
      funext (fun w=>congrArg center (hLeaf w).2.symm)
    obtain ⟨k,b,V,hM,_,_,hV⟩ := VisitGaussianV0704NativeMomentCover.indexed C B bank (grad C)
      (grad_lip C) X P t g₁ g₂
      (VisitGaussianV0704NativeMomentCover.noStamp C B (grad C) P t g₁ g₂) j.val
    have he : (fun w=>center (cmp C B (grad C) X P t g₁ g₂ j.val w)) =
        fun w=>center (V.run w).cmp := by
      funext w
      exact congrArg (fun u : VisitGaussianV0704Step17FixedTrace.Entry C=>center u.2.2.cmp) (hV w)
    have hLP : MemLp (fun w=>Y (P,w)) 2 (baseMeasure d) := (e.trans he).symm ▸ hM.2.center
    have hmax : rms (baseMeasure d) (fun w=>Y (P,w))≤Xmax C B (grad C) X P t g₁ g₂ := by
      rw [e]
      exact Finset.le_sup' (loadX C B (grad C) X P t g₁ g₂) (Finset.mem_univ (some (j.val,none)))
    have hA := (VisitGaussianV0704Step68ActualStoreCap.actual C B bank (grad C)
      (grad_lip C) hmode₀ X P t g₁ g₂).1
    have hB := hmax.trans (le_trans (le_add_of_nonneg_right (by unfold M;positivity)) hA)
    refine ⟨(memLp_two_iff_integrable_sq_norm hLP.aestronglyMeasurable).mp hLP,?_⟩
    rw [ColdStartV13.VisitGaussianV0704Step78IntegrateDecoderMomentum.sq_eq hLP.aestronglyMeasurable]
    have hM' : M X P=(1+‖X‖+Real.sqrt (d:ℝ))+‖P‖ := by unfold M;ring
    rw [←hM']
    exact pow_le_pow_left₀ lpNorm_nonneg hB 2
  have H := VisitGaussianV0704Step78IntegrateDecoderMomentum.actual Y hY.aestronglyMeasurable
    (e:=(C.q^4)⁻¹) (L:=1+‖X‖+Real.sqrt (d:ℝ)) (by positivity [C.frame.q_pos]) (by positivity) hFixed
  have hLP := (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mpr H.1
  refine ⟨(memLp_map_measure_iff continuous_id.aestronglyMeasurable hY.aemeasurable).mpr hLP,?_⟩
  rw [show ν=(μ).map Y from rfl,integral_map hY.aemeasurable (by fun_prop)]
  exact H.2.trans_eq (by congr 2;ring)

end
end ColdStartV13.VisitGaussianV0704Step106DecoderComparisonMoment
#print axioms ColdStartV13.VisitGaussianV0704Step106DecoderComparisonMoment.actual
