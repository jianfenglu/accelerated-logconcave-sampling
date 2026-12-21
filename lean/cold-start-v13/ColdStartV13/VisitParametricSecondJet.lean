import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Integral of twice spatially differentiable operator fields, at the
same fixed normalized precision/noise product, with local envelopes. -/
namespace ColdStartV13.VisitParametricSecondJet
open MeasureTheory Filter Set
open scoped Topology ContDiff

noncomputable section
variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω]

def firstJet (G : E → Ω → F) (x : E) (w : Ω) : E →L[ℝ] F :=
  fderiv ℝ (fun y => G y w) x

def secondJet (G : E → Ω → F) (x : E) (w : Ω) : E →L[ℝ] (E →L[ℝ] F) :=
  fderiv ℝ (fun y => firstJet G y w) x

/-- User-facing analytic premises are explicit: the first and second
spatial jets must have local common integrable bounds, not global bounds. -/
def localJetEnvelope (μ : Measure Ω) (G : E → Ω → F) (x : E) : Prop :=
  ∃ s : Set E, ∃ b₁ b₂ : Ω → ℝ, s∈𝓝 x ∧
    (∀ y∈s, AEStronglyMeasurable (G y) μ ∧ AEStronglyMeasurable (firstJet G y) μ ∧
      AEStronglyMeasurable (secondJet G y) μ) ∧
    Integrable (G x) μ ∧ Integrable b₁ μ ∧ Integrable b₂ μ ∧
    ∀ᵐ w ∂μ, ∀ y∈s, ‖firstJet G y w‖≤b₁ w ∧ ‖secondJet G y w‖≤b₂ w

theorem integrated_field_has_two_jets (μ : Measure Ω) (G : E → Ω → F)
    (hG : ∀ᵐ w ∂μ, ContDiff ℝ 2 (fun x => G x w))
    (hEnv : ∀ x, localJetEnvelope μ G x) :
    (∀ x, HasFDerivAt (fun y => ∫ w, G y w ∂μ) (∫ w, firstJet G x w ∂μ) x) ∧
    (∀ x, HasFDerivAt (fun y => ∫ w, firstJet G y w ∂μ) (∫ w, secondJet G x w ∂μ) x) ∧
    ContDiff ℝ 2 (fun y => ∫ w, G y w ∂μ) := by
  let A := fun y => ∫ w, G y w ∂μ
  let B := fun y => ∫ w, firstJet G y w ∂μ
  let C := fun y => ∫ w, secondJet G y w ∂μ
  have hA (x : E) : HasFDerivAt A (B x) x := by
    obtain ⟨s,b₁,b₂,hs,hM,hI,hb₁,hb₂,hDom⟩ := hEnv x
    have hDer : ∀ᵐ w ∂μ, ∀ y∈s, HasFDerivAt (fun z => G z w) (firstJet G y w) y :=
      hG.mono fun w hw y _ => (hw.differentiable (by norm_num) y).hasFDerivAt
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs
      ((show ∀ᶠ y in 𝓝 x, y∈s from hs).mono (fun y hy => (hM y hy).1)) hI (hM x (mem_of_mem_nhds hs)).2.1
      (hDom.mono fun w hw y hy => (hw y hy).1) hb₁ hDer
  have hB (x : E) : HasFDerivAt B (C x) x := by
    obtain ⟨s,b₁,b₂,hs,hM,hI,hb₁,hb₂,hDom⟩ := hEnv x
    have hx : x∈s := mem_of_mem_nhds hs
    have hDer : ∀ᵐ w ∂μ, ∀ y∈s, HasFDerivAt (fun z => firstJet G z w) (secondJet G y w) y :=
      hG.mono fun w hw y _ => ((hw.fderiv_right (m:=1) (by norm_num)).differentiable_one y).hasFDerivAt
    have hFirst : Integrable (firstJet G x) μ :=
      hb₁.mono' (hM x hx).2.1 (hDom.mono fun w hw => (hw x hx).1)
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs
      ((show ∀ᶠ y in 𝓝 x, y∈s from hs).mono (fun y hy => (hM y hy).2.1)) hFirst (hM x hx).2.2
      (hDom.mono fun w hw y hy => (hw y hy).2) hb₂ hDer
  have hC : Continuous C := continuous_iff_continuousAt.mpr fun x => by
    obtain ⟨s,b₁,b₂,hs,hM,hI,hb₁,hb₂,hDom⟩ := hEnv x
    refine tendsto_integral_filter_of_dominated_convergence b₂
      ((show ∀ᶠ y in 𝓝 x, y∈s from hs).mono (fun y hy => (hM y hy).2.2))
      ((show ∀ᶠ y in 𝓝 x, y∈s from hs).mono (fun y hy => hDom.mono fun w hw => (hw y hy).2)) hb₂ ?_
    filter_upwards [hG] with w hw
    exact ((hw.fderiv_right (m:=1) (by norm_num)).continuous_fderiv one_ne_zero).continuousAt.tendsto
  refine ⟨hA,hB,?_⟩
  change ContDiff ℝ (1+1) A
  rw [contDiff_succ_iff_fderiv]
  refine ⟨fun x => (hA x).differentiableAt,by simp,?_⟩
  rw [funext fun x => (hA x).fderiv,contDiff_one_iff_fderiv,funext fun x => (hB x).fderiv]
  exact ⟨fun x => (hB x).differentiableAt,hC⟩

end
end ColdStartV13.VisitParametricSecondJet

