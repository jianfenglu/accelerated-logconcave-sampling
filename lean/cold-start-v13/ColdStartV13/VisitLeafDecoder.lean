import ColdStartV13.VisitPathMetric
import ColdStartV13.VisitRMS
import ColdStartV13.ProxEllipsoid
import ColdStartV13.HeatPosteriorScoreMean

/-! Actual leaf-to-decoder coupling. Augment the original traversal law
with a conditional posterior sample at its comparison center. Its
pathwise center error and its posterior conditional radial moment
combine by Minkowski, not by an optimal-plan existence assertion. -/
namespace ColdStartV13.VisitLeafDecoder
open MeasureTheory ProbabilityTheory GaussianConvolution InnerProductSpace
open ColdStartV13.GaussianPosterior ColdStartV13.GibbsCurvature
open ColdStartV13.VisitPathMetric ColdStartV13.VisitRMS ColdStartV13.PosteriorMoments
open ColdStartV13.HeatPosteriorScoreMean ColdStartV13.ProxEllipsoid
open scoped ENNReal ProbabilityTheory NNReal RealInnerProductSpace

noncomputable section
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Conditional RMS control from the already-checked source posterior
Stein identity, in the manuscript's radius (not variance) argument. -/
theorem radial_second_at_radius {F : E→ℝ} (hF : Differentiable ℝ F)
    {α : ℝ} (hα : 0<α) (hSC : StrongConvexOn Set.univ α F)
    (hMode : ∀ x, F 0≤F x) {a : ℝ≥0} (hLip : LipschitzWith a (gradient F))
    {r : ℝ} (hr : 0<r) (x : E) :
    let : IsProbabilityMeasure (gibbs F) := gibbs_probability
      (gibbs_integrable_of_mode hα hSC hF.continuous 0 hMode)
    Integrable (fun y => ‖y-x‖^2) (posteriorKernel (gibbs F) r x) ∧
    (∫ y, ‖y-x‖^2 ∂(posteriorKernel (gibbs F) r x)) ≤
      2*r^2*(Module.finrank ℝ E:ℝ)+(a:ℝ)^2*r^4*‖x‖^2 := by
  intro hPr
  let := hPr
  have hI := gibbs_integrable_of_mode hα hSC hF.continuous 0 hMode
  have hLf := lipschitz_fderiv_of_gradient hLip
  have hD0 : fderiv ℝ F 0 = 0 :=
    ((show IsMinOn F Set.univ (0:E) from fun z _ => hMode z).isLocalMin Filter.univ_mem).fderiv_eq_zero
  have hD (z : E) : ‖fderiv ℝ F z‖ ≤ (a:ℝ)*‖z‖ := by
    simpa only [dist_eq_norm,hD0,sub_zero] using hLf.dist_le_mul z 0
  have hm (z y : E) : 0 ≤ (fderiv ℝ F z-fderiv ℝ F y) (z-y) := by
    have h := strong_gradient_monotone hSC hF y z
    rw [inner_sub_left,inner_gradient_left,inner_gradient_left] at h
    exact (mul_nonneg hα.le (sq_nonneg _)).trans h
  rw [posteriorKernel_apply]
  obtain ⟨hP,hx⟩ := ColdStartV13.PosteriorMoments.position_memLp (gibbs F) hr x
  let := hP
  have hXX : MemLp (fun y : E => y-x) 2 (posterior (gibbs F) r x) := hx.sub (memLp_const x)
  refine ⟨(memLp_two_iff_integrable_sq_norm hXX.aestronglyMeasurable).mp hXX,?_⟩
  have h := posterior_radial_second_le hF hLf hm hI (sq_pos_of_pos hr) x
  change (∫ y, ‖y-x‖^2 ∂(posterior (gibbs F) r x)) ≤
    2*r^2*(Module.finrank ℝ E:ℝ)+(r^2)^2*‖fderiv ℝ F x‖^2 at h
  refine h.trans (add_le_add le_rfl ?_)
  have hS := pow_le_pow_left₀ (norm_nonneg _) (hD x) 2
  calc
    _ ≤ (r^2)^2*((a:ℝ)*‖x‖)^2 := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by ring

theorem leaf_to_mixed_posterior {F : E→ℝ} (hF : Differentiable ℝ F)
    {α : ℝ} (hα : 0<α) (hSC : StrongConvexOn Set.univ α F)
    (hMode : ∀ x, F 0≤F x) {a : ℝ≥0} (hLip : LipschitzWith a (gradient F))
    {r : ℝ} (hr : 0<r) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : Ω→E} (hX : Measurable X) (hY : Measurable Y)
    (hLX : MemLp X 2 μ) (hD : MemLp (fun z => Y z-X z) 2 μ) :
    let : IsProbabilityMeasure (gibbs F) := gibbs_probability
      (gibbs_integrable_of_mode hα hSC hF.continuous 0 hMode)
    distance (μ.map Y) (posteriorKernel (gibbs F) r ∘ₘ μ.map X) ≤
      ENNReal.ofReal (rms μ (fun z => Y z-X z)+
        √(2*r^2*(Module.finrank ℝ E:ℝ)+(a:ℝ)^2*r^4*(∫ z, ‖X z‖^2 ∂μ))) := by
  intro hPr
  let := hPr
  let K := posteriorKernel (gibbs F) r
  let : IsMarkovKernel K := posteriorKernel_markov (gibbs F) hr
  let P := K.comap X hX
  let J := μ ⊗ₘ P
  have hFst : J.fst = μ := Measure.fst_compProd _ _
  have hSnd : J.snd = K ∘ₘ μ.map X := by
    rw [Measure.snd_compProd,← Measure.deterministic_comp_eq_map hX,Measure.comp_assoc,
      Kernel.comp_deterministic_eq_comap]
  have hQ (x : Ω) : Integrable (fun y => ‖y-X x‖^2) (P x) ∧
      (∫ y, ‖y-X x‖^2 ∂P x) ≤
        2*r^2*(Module.finrank ℝ E:ℝ)+(a:ℝ)^2*r^4*‖X x‖^2 :=
    radial_second_at_radius hF hα hSC hMode hLip hr (X x)
  let G (z : Ω×E) := z.2-X z.1
  have hG : Measurable G := measurable_snd.sub (hX.comp measurable_fst)
  have hG2 : Measurable (fun z : Ω×E => ‖G z‖^2) := hG.norm.pow_const _
  have hXi := (memLp_two_iff_integrable_sq_norm hLX.aestronglyMeasurable).mp hLX
  have hDom : Integrable (fun x => 2*r^2*(Module.finrank ℝ E:ℝ)+(a:ℝ)^2*r^4*‖X x‖^2) μ :=
    (integrable_const _).add (hXi.const_mul _)
  have hGram : Integrable (fun x => ∫ y, ‖G (x,y)‖^2 ∂P x) μ := by
    have hgm := hG2.stronglyMeasurable.integral_kernel_prod_right' (κ:=P)
    refine hDom.mono' hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact (hQ x).2
  have hGi : Integrable (fun z => ‖G z‖^2) J := by
    apply (Measure.integrable_compProd_iff hG2.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun x => (hQ x).1,?_⟩
    have heq : (fun x => ∫ y, ‖(‖G (x,y)‖^2)‖ ∂P x) =
        fun x => ∫ y, ‖G (x,y)‖^2 ∂P x := by
      funext x
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => Real.norm_of_nonneg (sq_nonneg ‖G (x,y)‖)
    rw [heq]
    exact hGram
  have hGbound : (∫ z, ‖G z‖^2 ∂J) ≤
        2*r^2*(Module.finrank ℝ E:ℝ)+(a:ℝ)^2*r^4*(∫ z, ‖X z‖^2 ∂μ) := by
    rw [Measure.integral_compProd hGi]
    refine (integral_mono hGram hDom (fun x => (hQ x).2)).trans_eq ?_
    rw [integral_add (integrable_const _) (hXi.const_mul _),integral_const,probReal_univ,one_smul,
      integral_const_mul]
  have hGnorm : eLpNorm G 2 J ≤ ENNReal.ofReal
      (√(2*r^2*(Module.finrank ℝ E:ℝ)+(a:ℝ)^2*r^4*(∫ z, ‖X z‖^2 ∂μ))) := by
    have h': (eLpNorm G 2 J)^2 = ENNReal.ofReal (∫ z, ‖G z‖^2 ∂J) := by
      have ht := eLpNorm_nnreal_pow_eq_lintegral (μ:=J) (p:=(2:NNReal))
        (by norm_num) hG.aestronglyMeasurable
      simpa only [NNReal.coe_ofNat,ENNReal.coe_ofNat,ENNReal.rpow_two,← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_integral_eq_lintegral_ofReal hGi
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)] using ht
    have hh : (eLpNorm G 2 J)^2 ≤ (ENNReal.ofReal
        (√(2*r^2*(Module.finrank ℝ E:ℝ)+(a:ℝ)^2*r^4*(∫ z, ‖X z‖^2 ∂μ))))^2 := by
      rw [h',← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt]
      · exact ENNReal.ofReal_le_ofReal hGbound
      · have hi : 0≤∫ z, ‖X z‖^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
        positivity
    exact (ENNReal.rpow_le_rpow_iff (show (0:ℝ)<2 by norm_num)).mp
      (by simpa only [ENNReal.rpow_two] using hh)
  have hMY : J.map (Y ∘ Prod.fst) = μ.map Y := by
    rw [← Measure.map_map hY measurable_fst]
    exact congrArg (fun ν : Measure Ω => ν.map Y) hFst
  have hActual := distance_le_map (Ω×E) J (hY.comp measurable_fst) (measurable_snd (α:=Ω) (β:=E))
  change distance (J.map (Y ∘ Prod.fst)) J.snd ≤ _ at hActual
  rw [hMY,hSnd] at hActual
  refine hActual.trans ?_
  have he : (fun z : Ω×E => (Y ∘ Prod.fst) z-z.2) =
      (fun z => Y z-X z) ∘ Prod.fst + (-G) := by
    funext z
    simp only [Function.comp_apply, Pi.add_apply, Pi.neg_apply,G]
    abel
  rw [he]
  have hDnorm : eLpNorm ((fun z => Y z-X z) ∘ Prod.fst) 2 J =
      ENNReal.ofReal (rms μ (fun z => Y z-X z)) := by
    change eLpNorm ((Y-X) ∘ Prod.fst) 2 J = _
    rw [← eLpNorm_map_measure (hY.sub hX).aestronglyMeasurable measurable_fst.aemeasurable]
    change eLpNorm (fun z => Y z-X z) 2 J.fst = _
    rw [hFst,rms,ENNReal.ofReal_toReal hD.ne]
  refine (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞)≤2)).trans ?_
  rw [hDnorm,eLpNorm_neg,ENNReal.ofReal_add (rms_nonneg _ _) (Real.sqrt_nonneg _)]
  exact add_le_add le_rfl hGnorm

/-- Explicit combined leaf bound before the final Gaussian smoothing.
The only path input is eq:impl-path, proved by the actual physical
fit chain. Both errors are incurred with coefficient one. -/
theorem leaf_to_unit_posterior {F : E→ℝ} (hF : Differentiable ℝ F)
    {α : ℝ} (hα : 0<α) (hSC : StrongConvexOn Set.univ α F)
    (hMode : ∀ x, F 0≤F x) {a : ℝ≥0} (hLip : LipschitzWith a (gradient F))
    {r : ℝ} (hr : 0<r) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : Ω→E} (hX : Measurable X) (hY : Measurable Y)
    (hLX : MemLp X 2 μ) (hD : MemLp (fun z => Y z-X z) 2 μ)
    (x₀ : E) {B : ℝ} (hB : 0≤B) :
    let : IsProbabilityMeasure (gibbs F) := gibbs_probability
      (gibbs_integrable_of_mode hα hSC hF.continuous 0 hMode)
    distance (posteriorKernel (gibbs F) r ∘ₘ μ.map X) (posterior (gibbs F) 1 x₀) ≤
      ENNReal.ofReal B →
    distance (μ.map Y) (posterior (gibbs F) 1 x₀) ≤
      ENNReal.ofReal (rms μ (fun z => Y z-X z)+
        √(2*r^2*(Module.finrank ℝ E:ℝ)+(a:ℝ)^2*r^4*(∫ z, ‖X z‖^2 ∂μ))+B) := by
  intro hPr hPath
  let := hPr
  let : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (μ.map Y) := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  let : IsMarkovKernel (posteriorKernel (gibbs F) r) := posteriorKernel_markov (gibbs F) hr
  have hR := leaf_to_mixed_posterior hF hα hSC hMode hLip hr μ hX hY hLX hD
  refine (distance_triangle (μ.map Y) (posteriorKernel (gibbs F) r ∘ₘ μ.map X) _).trans ?_
  rw [ENNReal.ofReal_add (add_nonneg (rms_nonneg _ _) (Real.sqrt_nonneg _)) hB]
  exact add_le_add hR hPath

end
end ColdStartV13.VisitLeafDecoder

#print axioms ColdStartV13.VisitLeafDecoder.radial_second_at_radius
#print axioms ColdStartV13.VisitLeafDecoder.leaf_to_mixed_posterior
#print axioms ColdStartV13.VisitLeafDecoder.leaf_to_unit_posterior
