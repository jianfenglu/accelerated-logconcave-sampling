import ColdStartV13.VisitCenterProjected
import Mathlib.Probability.Kernel.Composition.Prod

/-! The exact center kernel preserves the latent posterior after the
smaller-noise posterior is mixed back. Iteration uses actual kernels,
so the noisy path telescopes for every fixed starting center. -/
namespace ColdStartV13.VisitCenterTelescope

open MeasureTheory ProbabilityTheory GaussianConvolution
open ColdStartV13.VisitCenterProjected ColdStartV13.VisitCenterWasserstein
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianObservationTwo
open scoped ENNReal ProbabilityTheory
open private measurable_channelNoise radius_sq from ColdStartV13.GaussianObservationTwo

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem posterior_preserved_by_center (p : Measure E) [IsProbabilityMeasure p] (x : E)
    {r g₁ g₂ : ℝ} (hr : 0<r) (hg : g₁^2+g₂^2<1) :
    posteriorKernel p (r*noiseScale g₁ g₂) ∘ₘ centerChannel p x r (g₁^2+g₂^2) =
      posterior p r x := by
  let L := pairObservationJoint p x r g₁ g₂
  let C := fun z : E×E => x+r • (g₁ • z.1+g₂ • z.2)
  let K := posteriorKernel p (r*noiseScale g₁ g₂)
  let Kobs := pairPosteriorKernel p x r g₁ g₂
  have hC : Measurable C := by unfold C; fun_prop
  let G := fun z : E×(E×E) =>
    ((((g₁/r) • (z.1-x),(g₂/r) • (z.1-x))+channelNoise g₁ g₂ z.2),z.1)
  have hG : Measurable G := by
    have hN := measurable_channelNoise (E:=E) g₁ g₂
    unfold G
    fun_prop
  let : IsProbabilityMeasure (posterior p r x) := (ColdStartV13.PosteriorMoments.position_memLp p hr x).1
  let : IsProbabilityMeasure L :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr
      (inferInstance : IsProbabilityMeasure ((posterior p r x).prod ((stdGaussian E).prod (stdGaussian E))))
  have hSnd : L.snd = posterior p r x := by
    change (((posterior p r x).prod ((stdGaussian E).prod (stdGaussian E))).map G).map Prod.snd = _
    rw [Measure.map_map measurable_snd hG]
    change (((posterior p r x).prod ((stdGaussian E).prod (stdGaussian E))).map Prod.fst) = _
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hMap : L.fst.map C = centerChannel p x r (g₁^2+g₂^2) := by
    rw [Measure.fst,Measure.map_map hC measurable_fst]
    exact center_read_projected p x hr g₁ g₂
  have hComp : K ∘ₘ L.fst.map C = Kobs ∘ₘ L.fst := by
    ext s hs
    rw [Measure.bind_apply hs K.aemeasurable,Measure.bind_apply hs Kobs.aemeasurable,
      lintegral_map (K.measurable_coe hs) hC]
    apply lintegral_congr
    intro z
    rw [show K (C z) = Kobs z by
      rw [show Kobs z = posterior p (r*noiseScale g₁ g₂) (C z) from pairPosteriorKernel_apply p x r g₁ g₂ z]
      exact posteriorKernel_apply _ _ _]
  have hKobs : IsMarkovKernel Kobs := pairPosteriorKernel_markov p x hr hg
  let := hKobs
  have hFac : L = L.fst ⊗ₘ Kobs := pairObservationJoint_disintegrates p x hr hg
  rw [← hMap,hComp,← Measure.snd_compProd,← hFac,hSnd]

theorem measurable_center_update (r t : ℝ) :
    Measurable (fun x : E×(E×E) => blend t (r*Real.sqrt (t*(1-t))) x.1 x.2.1 x.2.2) := by
  unfold blend
  fun_prop

def centerKernel (p : Measure E) [IsProbabilityMeasure p] (r t : ℝ) : Kernel E E :=
  ((Kernel.id ×ₖ (posteriorKernel p r ×ₖ Kernel.const E (stdGaussian E))).map
    (fun x : E×(E×E) => blend t (r*Real.sqrt (t*(1-t))) x.1 x.2.1 x.2.2))

theorem centerKernel_apply (p : Measure E) [IsProbabilityMeasure p] {r : ℝ} (hr : 0<r)
    (t : ℝ) (x : E) : centerKernel p r t x = centerChannel p x r t := by
  have hK : IsMarkovKernel (posteriorKernel p r) := posteriorKernel_markov p hr
  let := hK
  let : IsProbabilityMeasure (posterior p r x) := (ColdStartV13.PosteriorMoments.position_memLp p hr x).1
  rw [centerKernel,Kernel.map_apply _ (measurable_center_update _ _),
    Kernel.prod_apply,Kernel.id_apply,Kernel.prod_apply,Kernel.const_apply,posteriorKernel_apply,
    Measure.dirac_prod,Measure.map_map (measurable_center_update _ _) measurable_prodMk_left]
  rfl

theorem posterior_comp_center (p : Measure E) [IsProbabilityMeasure p]
    {r g₁ g₂ : ℝ} (hr : 0<r) (hg : g₁^2+g₂^2<1) :
    (posteriorKernel p (r*noiseScale g₁ g₂) ∘ₖ centerKernel p r (g₁^2+g₂^2)) =
      posteriorKernel p r := by
  have h (x : E) : (posteriorKernel p (r*noiseScale g₁ g₂) ∘ₖ
      centerKernel p r (g₁^2+g₂^2)) x = posteriorKernel p r x := by
    rw [Kernel.comp_apply,centerKernel_apply p hr,posteriorKernel_apply]
    exact posterior_preserved_by_center p x hr hg
  ext x s hs
  rw [h x]

theorem posterior_center_chain (p : Measure E) [IsProbabilityMeasure p]
    (r u v : ℕ → ℝ) (m : ℕ → Measure E)
    (hr : ∀ i, 0<r i) (hg : ∀ i, (u i)^2+(v i)^2<1)
    (hs : ∀ i, r (i+1) = r i * noiseScale (u i) (v i))
    (hm : ∀ i, m (i+1) = centerKernel p (r i) ((u i)^2+(v i)^2) ∘ₘ m i) :
    ∀ i, posteriorKernel p (r i) ∘ₘ m i = posteriorKernel p (r 0) ∘ₘ m 0 := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [hm i,hs i,Measure.comp_assoc,posterior_comp_center p (hr i) (hg i)]
    exact ih

end
end ColdStartV13.VisitCenterTelescope
