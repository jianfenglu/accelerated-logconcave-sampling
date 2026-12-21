import ColdStartV13.V0903SampledOU
import ColdStartV13.V0903NestedScore
import ColdStartV13.HeatRuleMoments
import ColdStartV13.RelativeScoreFisher

namespace ColdStartV13.V0903ShearDefect
open MeasureTheory ProbabilityTheory InformationTheory Filter Real ContinuousLinearMap
open ColdStartV13.HeatNoiseScore
open ColdStartV13.V0903OUFibre (observe variance law rel)
open ColdStartV13.V0903NestedScore (keep absolute coord)
open ColdStartV13.V0903SampledOU (draw)
open ColdStartV13.RetainedHeatNoiseScore (measurable_conditional_logScore)
open ColdStartV13.TwoNoiseScoreLaws (compProd_prod_gaussian)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.RelativeDeBruijn (logRatio)
open ColdStartV13.ExactLMCMixing (quadratic quadratic_integrable quadratic_strongConvex gaussian_eq_gibbs_quadratic)
open ColdStartV13.TauCetiPort
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {A S D E : Type*} [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def momentum (μ : Measure A) [IsProbabilityMeasure μ] (s : A→S) (x : A→E)
    (b : ℝ) (z : A×E) : E := b⁻¹ • (absolute μ s x (variance b) z-
      logDensityScore (stdGaussian E) (variance b) (coord x (variance b) z))

private theorem rescale {b : ℝ} (hb : b∈Set.Ioo (0:ℝ) 1) (z : E×E) :
    observe b z=b • heatObservation (variance b) z := by
  have hv := (V0903OUFibre.gain_to_heat (stdGaussian E) hb).1
  have b2 : b^2≤1 := by nlinarith [mul_pos (sub_pos.mpr hb.2) (show 0<1+b by linarith [hb.1])]
  have e : b*sqrt (variance b)=sqrt (1-b^2) := by
    apply (sq_eq_sq₀ (mul_nonneg hb.1.le (sqrt_nonneg _)) (sqrt_nonneg _)).mp
    rw [mul_pow,sq_sqrt hv.le,sq_sqrt (sub_nonneg.mpr b2)]
    dsimp only [V0903OUFibre.variance]; field_simp [hb.1.ne']
  simp only [observe,heatObservation,smul_add,smul_smul,e]

/-- At the actual observed coordinate the Euclidean Riesz score has
exactly the norm of the spatial derivative of the true log-density ratio.
No change of scale in the energy is tacit. -/
theorem physical_norm (p : Measure E) [IsProbabilityMeasure p] {b : ℝ}
    (hb : b∈Set.Ioo (0:ℝ) 1) (z : E×E) :
    let v := variance b
    let y := heatObservation v z
    ‖fderiv ℝ (rel p b) (observe b z)‖ =
      ‖b⁻¹ • (logDensityScore p v y-logDensityScore (stdGaussian E) v y)‖ := by
  intro v y
  let γ := stdGaussian E
  have hv : 0<v := (V0903OUFibre.gain_to_heat p hb).1
  let L := logRatio (density p v) (density γ v)
  let B := b⁻¹ • (ContinuousLinearMap.id ℝ E)
  obtain ⟨hc,hp⟩ := gaussian_density_contDiff_pos p hv
  obtain ⟨hd,hq⟩ := gaussian_density_contDiff_pos γ hv
  have hL : ContDiff ℝ 2 L := (hc.log (fun x=>(hp x).ne')).sub (hd.log (fun x=>(hq x).ne'))
  have hy : B (b • y)=y := by simp [B,smul_smul,hb.1.ne']
  have hD := ((hL.differentiable (by norm_num) (B (b • y))).hasFDerivAt.comp (b • y) B.hasFDerivAt).fderiv
  have hder : fderiv ℝ (rel p b) (observe b z)=b⁻¹ • fderiv ℝ L y := by
    rw [rescale hb]
    change fderiv ℝ (L ∘ B) (b • y)=_
    rw [hD,hy]
    ext1 u
    simp [B]
  rw [hder,norm_smul,norm_smul,RelativeScoreFisher.relative_logScore_norm p γ hv y]

/-- Disintegration of the *physical draw* itself identifies the integral of
the fibre Fisher with the squared momentum mark on that original draw. -/
theorem energy (μ : Measure A) [IsProbabilityMeasure μ] (s : A→S) (x : A→E)
    (hs : Measurable s) (hx : Measurable x) {b : ℝ} (hb : b∈Set.Ioo (0:ℝ) 1)
    (hm : MemLp (momentum μ s x b) 2 (μ.prod (stdGaussian E))) :
    (∫ a,∫o,‖fderiv ℝ (rel (condDistrib x s μ a) b) o‖^2 ∂law (condDistrib x s μ a) b ∂μ.map s)=
      ∫ z,‖momentum μ s x b z‖^2 ∂μ.prod (stdGaussian E) := by
  let v := variance b
  let γ := stdGaussian E
  let P := μ.prod γ
  let q := μ.map s
  let κ := condDistrib x s μ
  let η := κ ×ₖ Kernel.const S γ
  let A₀ := fun z : S×(E×E)=>b⁻¹ • (logDensityScore (κ z.1) v (heatObservation v z.2) -
    logDensityScore γ v (heatObservation v z.2))
  let F := fun z : S×(E×E)=>‖A₀ z‖^2
  let J := fun z=>(s z,x z)
  let Φ := fun z : A×E=>(s z.1,(x z.1,z.2))
  have mJ : Measurable J := hs.prodMk hx
  have mΦ : Measurable Φ := (hs.comp measurable_fst).prodMk ((hx.comp measurable_fst).prodMk measurable_snd)
  let : IsProbabilityMeasure q := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  have hq : q ⊗ₘ κ=μ.map J := compProd_map_condDistrib hs.aemeasurable hx.aemeasurable
  have eq : P.map Φ=q ⊗ₘ η := by
    rw [←compProd_prod_gaussian q κ,hq]
    have e : (μ.map J).prod γ=P.map (Prod.map J id) := by
      simpa only [Measure.map_id] using Measure.map_prod_map μ γ mJ measurable_id
    rw [e,Measure.map_map MeasurableEquiv.prodAssoc.measurable (mJ.prodMap measurable_id)]
    rfl
  have hv : 0<v := (V0903OUFibre.gain_to_heat γ hb).1
  have mY : Measurable (heatObservation (E:=E) v) := (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
  have mV := mY.comp (measurable_snd : Measurable (Prod.snd : S×(E×E)→E×E))
  have m₀ : StronglyMeasurable (fun z : S×(E×E)=>logDensityScore (κ z.1) v (heatObservation v z.2)) :=
    (measurable_conditional_logScore κ hv).comp_measurable (measurable_fst.prodMk mV)
  have m₁ : StronglyMeasurable (fun z : S×(E×E)=>logDensityScore γ v (heatObservation v z.2)) :=
    (measurable_conditional_logScore (Kernel.const Unit γ) hv).comp_measurable
      ((measurable_const (a:=())).prodMk mV)
  have mA : StronglyMeasurable A₀ := (m₀.sub m₁).const_smul _
  have mF : StronglyMeasurable F := mA.norm.pow 2
  have iF : Integrable F (q ⊗ₘ η) := by
    rw [←eq]
    exact (integrable_map_measure mF.aestronglyMeasurable mΦ.aemeasurable).2 (hm.integrable_norm_pow' (p:=2))
  have eF (a : S) : (∫o,‖fderiv ℝ (rel (κ a) b) o‖^2 ∂law (κ a) b)=∫z,F (a,z) ∂η a := by
    have hC := (gaussian_density_contDiff_pos (κ a) hv)
    have hD := (gaussian_density_contDiff_pos γ hv)
    let B := b⁻¹ • (ContinuousLinearMap.id ℝ E)
    have hR : ContDiff ℝ 2 (rel (κ a) b) :=
      ((hC.1.log (fun y=>(hC.2 y).ne')).sub (hD.1.log (fun y=>(hD.2 y).ne'))).comp B.contDiff
    have mf : StronglyMeasurable (fun o=>‖fderiv ℝ (rel (κ a) b) o‖^2) :=
      ((hR.continuous_fderiv (by norm_num)).norm.pow 2).stronglyMeasurable
    dsimp only [η,law]
    rw [Kernel.prod_apply,Kernel.const_apply,integral_map (φ:=observe (E:=E) b)
      (f:=fun o=>‖fderiv ℝ (rel (κ a) b) o‖^2) (show AEMeasurable (observe (E:=E) b) ((κ a).prod γ) from (show Measurable (observe (E:=E) b) from by unfold observe; fun_prop).aemeasurable) mf.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ (fun z=>congrArg (fun r : ℝ=>r^2) (physical_norm (κ a) hb z))
  calc
    _=∫a,∫z,F (a,z) ∂η a ∂q := integral_congr_ae (ae_of_all _ eF)
    _=∫z,F z ∂q ⊗ₘ η := (Measure.integral_compProd iF).symm
    _=∫z,F z ∂P.map Φ := by rw [eq]
    _=_ := integral_map mΦ.aemeasurable mF.aestronglyMeasurable

/-- Exact D₂ identity with the true squared difference on the same raw tape.
All integrability premises on projected momentum, reference score and
conditional priors are discharged by finite entropy of the old joint law. -/
theorem actual [Nontrivial E] (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure S)
    [IsProbabilityMeasure ν] (s : A→S) (x : A→E) (d : S→D) (hs : Measurable s)
    (hx : Measurable x) (hd : Measurable d)
    (hK : klDiv (μ.map (fun a=>(s a,x a))) (ν.prod (stdGaussian E))≠⊤)
    {b : ℝ} (hb : b∈Set.Ioo (0:ℝ) 1) :
    let γ := stdGaussian E
    let P := μ.prod γ
    let w₀ := momentum μ s x b
    let wₓ := momentum μ (d ∘ s) x b
    let H := fun t=>(klDiv (draw μ s x t) (ν.prod γ)).toReal-
      (klDiv (draw μ (d ∘ s) x t) ((ν.map d).prod γ)).toReal
    MemLp w₀ 2 P ∧ MemLp wₓ 2 P ∧
      HasDerivAt H (b⁻¹*(∫z,‖w₀ z-wₓ z‖^2 ∂P)) b := by
  intro γ P w₀ wₓ H
  let v := variance b
  let Y := coord x v
  let g := logDensityScore γ v
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsProbabilityMeasure (μ.map x) := (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).2 inferInstance
  have hv : 0<v := (V0903OUFibre.gain_to_heat γ hb).1
  have h := klDiv_map_le (μ.map (fun a=>(s a,x a))) (ν.prod γ) (measurable_snd : Measurable (Prod.snd : S×E→E))
  rw [Measure.map_snd_prod,measure_univ,one_smul,Measure.map_map measurable_snd (hs.prodMk hx)] at h
  have hkx : klDiv (μ.map x) γ≠⊤ := ne_of_lt (h.trans_lt hK.lt_top)
  obtain ⟨α,hα,hEx⟩ := ExponentialSquareMoment.of_gaussian γ
  have ex : Integrable (fun y=>exp (α*‖y-(0:E)‖^2)) γ := by simpa using hEx
  have hp := GibbsTransportAllLaws.numerator_memLp_two_of_entropy_exp_moment (μ.map x) γ hkx hα 0 ex
  have hX : MemLp x 2 μ := (memLp_map_measure_iff stronglyMeasurable_id.aestronglyMeasurable hx.aemeasurable).1 hp
  have hY : MemLp Y 2 P := (hX.comp_fst γ).add (((show MemLp (id : E→E) 2 γ from IsGaussian.memLp_two_id).comp_snd μ).const_smul _)
  let W := quadratic (E:=E) 1
  have hW : Continuous W := by change Continuous (fun x : E=>(1:ℝ)/2*‖x‖^2); fun_prop
  have hL : LipschitzWith (⟨v⁻¹,inv_nonneg.mpr hv.le⟩ : ℝ≥0) g := by
    change LipschitzWith _ (logDensityScore (stdGaussian E) v)
    rw [gaussian_eq_gibbs_quadratic]
    exact HeatRuleMoments.heatLogScore_lipschitz hW (quadratic_integrable one_pos) zero_le_one (quadratic_strongConvex 1) hv
  let f := fun y=>g y-g 0
  have hLf : LipschitzWith (⟨v⁻¹,inv_nonneg.mpr hv.le⟩ : ℝ≥0) f :=
    LipschitzWith.of_dist_le_mul (fun y z=>by simpa only [f,dist_eq_norm,sub_sub_sub_cancel_right] using hL.dist_le_mul y z)
  have hm := hLf.comp_memLp (by simp [f]) hY
  have hR : MemLp (fun z=>g (Y z)) 2 P := (hm.add (memLp_const (g 0))).ae_eq
    (ae_of_all _ (fun z=>by simp [f,Function.comp_def]))
  obtain ⟨i0,ix,_,eq⟩ := V0903NestedScore.project μ s x d hs hx hd (hX.integrable (by norm_num)) hv
    b⁻¹ g hL.continuous.stronglyMeasurable hR
  have hrate := V0903SampledOU.drop μ ν s x d hs hx hd hK hb
  refine ⟨i0,ix,hrate.congr_deriv ?_⟩
  rw [energy μ s x hs hx hb i0,energy μ (d ∘ s) x (hd.comp hs) hx hb ix]
  exact congrArg (fun y : ℝ=>b⁻¹*y) eq.symm

end
end ColdStartV13.V0903ShearDefect
#print axioms ColdStartV13.V0903ShearDefect.actual
