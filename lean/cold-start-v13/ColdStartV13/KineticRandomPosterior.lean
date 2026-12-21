import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatPosteriorJointMoments

/-! The shifted noisy endpoint retains the original Gaussian posterior. -/
namespace ColdStartV13.KineticRandomPosterior
open MeasureTheory ProbabilityTheory Set Filter
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.GaussianPosterior
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section
variable {Ω S B A : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace B] [MeasurableSpace A]

/-- Measurably randomizing Y with an independent Markov draw does not
change the conditional law of X given Y, even after the draw is retained. -/
theorem append_posterior_joint (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω→S} {X : Ω→A} (hY : Measurable Y) (hX : Measurable X)
    (L : Kernel S A) [IsMarkovKernel L] (K : Kernel S B) [IsMarkovKernel K]
    (hJ : μ.map (fun z => (Y z,X z)) = μ.map Y ⊗ₘ L) :
    (μ ⊗ₘ K.comap Y hY).map (fun z : Ω×B => ((Y z.1,z.2),X z.1)) =
       ((μ.map Y) ⊗ₘ K) ⊗ₘ L.comap Prod.fst measurable_fst := by
  let J := fun z => (Y z,X z)
  have hJM : Measurable J := hY.prodMk hX
  let μY := μ.map Y
  let : IsProbabilityMeasure μY := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  let F := fun z : Ω×B => ((Y z.1,z.2),X z.1)
  have hF : Measurable F := ((hY.comp measurable_fst).prodMk measurable_snd).prodMk (hX.comp measurable_fst)
  apply Measure.ext_of_lintegral
  intro f hf
  let g := fun z : (S×A)×B => f ((z.1.1,z.2),z.1.2)
  have hg : Measurable g := hf.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  let h := fun z : (S×B)×A => f (z.1,z.2)
  have hh : Measurable h := hf
  let KA : Kernel (S×A) B := K.comap Prod.fst measurable_fst
  let LB : Kernel (S×B) A := L.comap Prod.fst measurable_fst
  have hgL := hg.lintegral_kernel_prod_right' (κ := KA)
  have hhL := hh.lintegral_kernel_prod_right' (κ := LB)
  rw [lintegral_map hf hF]
  change (∫⁻ z, (f ∘ F) z ∂(μ ⊗ₘ K.comap Y hY)) = ∫⁻ z, f z ∂(μY ⊗ₘ K ⊗ₘ L.comap Prod.fst measurable_fst)
  rw [Measure.lintegral_compProd (hf.comp hF),Measure.lintegral_compProd hf]
  change (∫⁻ z, ∫⁻ b, f ((Y z,b),X z) ∂(K (Y z)) ∂μ) =
    ∫⁻ t : S×B, ∫⁻ a, f (t,a) ∂(L t.1) ∂(μY ⊗ₘ K)
  -- Rewrite the original joint draw (Y,X) using its actual disintegration.
  change (∫⁻ z, (∫⁻ b, g (J z,b) ∂(KA (J z))) ∂μ) = _
  rw [← lintegral_map hgL hJM,show μ.map J = μY ⊗ₘ L from hJ,Measure.lintegral_compProd hgL]
  change _ = ∫⁻ t : S×B, ∫⁻ a, h (t,a) ∂(LB t) ∂(μY ⊗ₘ K)
  rw [Measure.lintegral_compProd hhL]
  apply lintegral_congr
  intro s
  change (∫⁻ a, ∫⁻ b, f ((s,b),a) ∂(K s) ∂(L s)) =
    ∫⁻ b, ∫⁻ a, f ((s,b),a) ∂(L s) ∂(K s)
  apply lintegral_lintegral_swap
  exact (hf.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Its specialization to independent standard Gaussian noise on an
arbitrary original phase space, with the actual observed variance v
and transport kernel depending only on the noisy observation. -/
theorem randomized_gaussian_posterior (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω→E} (hX : Measurable X) {v : ℝ} (hv : 0 < v)
    (K : Kernel E E) [IsMarkovKernel K] :
    let p := μ.map X
    let Y := fun z : Ω×E => X z.1+Real.sqrt v • z.2
    let hY : Measurable Y := by dsimp only [Y]; fun_prop
    let μg := μ.prod (stdGaussian E)
    let L := posteriorKernel p (Real.sqrt v)
    (μg ⊗ₘ K.comap Y hY).map (fun z : (Ω×E)×E => ((Y z.1,z.2),X z.1.1)) =
      ((heatLaw p v) ⊗ₘ K) ⊗ₘ L.comap Prod.fst measurable_fst := by
  dsimp only
  let p := μ.map X
  let : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let r := Real.sqrt v
  let μg := μ.prod (stdGaussian E)
  let Y := fun z : Ω×E => X z.1+r • z.2
  have hY : Measurable Y := by unfold Y; fun_prop
  let L := posteriorKernel p r
  let : IsMarkovKernel L := posteriorKernel_markov p (Real.sqrt_pos.mpr hv)
  let A := fun z : E×E => (z.1+r • z.2,z.1)
  have hA : Measurable A := by unfold A; fun_prop
  have hJ : μg.map (fun z => (Y z,X z.1)) = observationJoint p r := by
    have hP : (p.prod (stdGaussian E)) = μg.map (Prod.map X id) := by
      have hh := Measure.map_prod_map μ (stdGaussian E) hX measurable_id
      simpa only [Measure.map_id] using hh
    unfold observationJoint
    change _ = (p.prod (stdGaussian E)).map A
    rw [hP,Measure.map_map hA (hX.prodMap measurable_id)]
    rfl
  have hObs : (observationJoint p r).fst = heatLaw p v := by
    unfold observationJoint Measure.fst heatLaw
    rw [Measure.map_map measurable_fst hA]
    rfl
  have hLaw : μg.map Y = heatLaw p v := by
    have hMap : Measurable (fun z : Ω×E => (Y z,X z.1)) := hY.prodMk (hX.comp measurable_fst)
    rw [← hObs,← hJ,Measure.fst,Measure.map_map measurable_fst hMap]
    rfl
  have hT := observationJoint_disintegrates_fst p (Real.sqrt_pos.mpr hv)
  rw [hObs] at hT
  have h := append_posterior_joint μg hY (hX.comp measurable_fst) L K
    (hJ.trans (hT.trans (by rw [hLaw])))
  rw [hLaw] at h
  exact h

end
end ColdStartV13.KineticRandomPosterior

#print axioms ColdStartV13.KineticRandomPosterior.append_posterior_joint
#print axioms ColdStartV13.KineticRandomPosterior.randomized_gaussian_posterior

#assert_standard_axioms ColdStartV13.KineticRandomPosterior.append_posterior_joint
#assert_standard_axioms ColdStartV13.KineticRandomPosterior.randomized_gaussian_posterior
