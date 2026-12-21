import ColdStartV13.VisitImpulseNativePhaseSource

namespace ColdStartV13.VisitImpulseNativePhaseDraw
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.VisitImpulseNativePhaseSource
open scoped ProbabilityTheory ENNReal
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "G" => (((X × X) × X) × A)

def draw (β : ℝ) (e : Fin m → ℝ) (z : G) : X × A :=
  (z.1.1.1, install β e (observe β (z.1.1.2,z.1.2),z.2))

theorem draw_meas (β : ℝ) (e : Fin m → ℝ) : Measurable (draw (d:=d) β e) := by
  have h : Measurable (fun z : G => (z.1.1.2,z.1.2)) := by fun_prop
  exact ((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
    ((install_meas β e).comp (((observe_meas β).comp h).prodMk measurable_snd))

/-- Joint sampling identity for the literal original source Λ. The
phase kernel draw is the native affine replacement of the Gaussian
array, leaving the old position exactly unchanged. -/
theorem law (Λ : Measure (X × X)) [IsProbabilityMeasure Λ] (β : ℝ) (e : Fin m → ℝ) :
    phase Λ β e = (((Λ.prod (stdGaussian X)).prod (stdGaussian A)).map (draw β e)) := by
  let γ := stdGaussian X
  let Γ := stdGaussian A
  let d₀ : G → X × A := draw (d:=d) β e
  have hd₀ : Measurable d₀ := draw_meas β e
  ext s hs
  let f : X × A → ℝ≥0∞ := s.indicator 1
  have hf : Measurable f := measurable_const.indicator hs
  let F : G → ℝ≥0∞ := f ∘ d₀
  let T : (X × X) × X → ℝ≥0∞ := fun z => ∫⁻ a, F (z,a) ∂Γ
  let U : X × X → ℝ≥0∞ := fun z => ∫⁻ g, T (z,g) ∂γ
  have hF : Measurable F := hf.comp hd₀
  have hT : Measurable T := hF.lintegral_prod_right'
  have hU : Measurable U := hT.lintegral_prod_right'
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  change (∫⁻ z, f z ∂phase Λ β e) = ∫⁻ z, f z ∂(((Λ.prod γ).prod Γ).map d₀)
  rw [phase_lintegral Λ β e f hf, lintegral_map hf hd₀]
  change (∫⁻ x, ∫⁻ a, f (x,a) ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst ∂Λ.fst) =
    ∫⁻ z, F z ∂((Λ.prod γ).prod Γ)
  rw [lintegral_prod F hF.aemeasurable]
  change _ = ∫⁻ z, T z ∂(Λ.prod γ)
  rw [lintegral_prod T hT.aemeasurable]
  change _ = ∫⁻ z, U z ∂Λ
  have hdis := Measure.lintegral_compProd (μ:=Λ.fst) (κ:=Λ.condKernel) hU
  rw [Λ.disintegrate Λ.condKernel] at hdis
  rw [hdis]
  apply lintegral_congr
  intro x
  let μ := Λ.condKernel x
  let fₓ : A → ℝ≥0∞ := fun a => f (x,a)
  have hfₓ : Measurable fₓ := hf.comp (measurable_const.prodMk measurable_id)
  have hM := Measure.map_prod_map (μ.prod γ) Γ (observe_meas β) measurable_id
  rw [Measure.map_id] at hM
  change (retainedLaw μ β).prod Γ = _ at hM
  change (∫⁻ a, fₓ a ∂(sourceRetainedJoint μ (axis β e) β).fst) = ∫⁻ v, U (x,v) ∂μ
  rw [VisitImpulseLocalRawMoments.source_map]
  change (∫⁻ a, fₓ a ∂(((retainedLaw μ β).prod Γ).map (install β e))) = _
  rw [lintegral_map hfₓ (install_meas β e), hM]
  have hfi : Measurable (fun a : X × A => fₓ (install β e a)) := hfₓ.comp (install_meas β e)
  rw [lintegral_map hfi ((observe_meas β).prodMap measurable_id)]
  let S : (X × X) × A → G := fun z => (((x,z.1.1),z.1.2),z.2)
  have hS : Measurable S := by unfold S; fun_prop
  change (∫⁻ z, F (S z) ∂((μ.prod γ).prod Γ)) = ∫⁻ v, U (x,v) ∂μ
  have hFS : Measurable (fun z : (X × X) × A => F (S z)) := hF.comp hS
  rw [lintegral_prod _ hFS.aemeasurable]
  change (∫⁻ z, T ((x,z.1),z.2) ∂(μ.prod γ)) = ∫⁻ v, U (x,v) ∂μ
  have hJ : Measurable (fun z : X × X => ((x,z.1),z.2)) := by fun_prop
  exact lintegral_prod _ (hT.comp hJ).aemeasurable

end
end ColdStartV13.VisitImpulseNativePhaseDraw
#print axioms ColdStartV13.VisitImpulseNativePhaseDraw.law
