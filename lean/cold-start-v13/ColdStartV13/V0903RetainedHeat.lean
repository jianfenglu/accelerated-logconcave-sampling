import ColdStartV13.HeatConditionalDissipation
import ColdStartV13.GibbsTransportAllLaws
import ColdStartV13.ExactLMCMixing
import ColdStartV13.ExponentialSquareMoment
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace ColdStartV13.V0903RetainedHeat
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (relativeFisher heatLaw_klDiv_le isProbabilityMeasure_heatLaw)
open ColdStartV13.HeatPosteriorLowerOnly (ct_heat_lowerOnly)
open ColdStartV13.HeatPositiveCurvatureDeBruijn (observedFisher_eq_heatFisher)
open ColdStartV13.ExactLMCMixing (quadratic quadratic_integrable quadratic_strongConvex gaussian_eq_gibbs_quadratic)
open ColdStartV13.HeatConditionalDissipation (heatJoint heatKernel heatKernel_comp_apply heatJoint_eq_compProd)
open ColdStartV13.GibbsCurvature (gibbs gibbs_probability)
open ColdStartV13.TauCetiPort
open scoped ENNReal Topology ProbabilityTheory
noncomputable section
variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] 

/-- Differentiate the actual joint entropy with an arbitrary retained side.
Finiteness of the initial joint KL supplies an integrable local majorant for the
fibre rates, via the existing conditional heat Fisher bound. In particular there
is no hypothesis of uniform conditional moments, scores, or regular conditional
densities. Works verbatim for the two different retained sides of projection 2. -/
theorem actual (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel A E) [IsMarkovKernel κ] (hinit : klDiv (μ ⊗ₘ κ) (ν.prod (stdGaussian E))≠⊤)
    {v : ℝ} (hv : 0<v) :
    let q := stdGaussian E
    let H := fun t=>klDiv (heatJoint μ κ t) (ν.prod (heatLaw q t))
    let I := fun a=>relativeFisher (κ a) q v
    H v≠⊤ ∧ Integrable I μ ∧ HasDerivAt (fun t=>(H t).toReal) (-(∫a,I a ∂μ)/2) v := by
  intro q H I
  let W := quadratic (E:=E) 1
  have eqQ : q=gibbs W := gaussian_eq_gibbs_quadratic
  have hW : Continuous W := by change Continuous (fun x : E=>(1:ℝ)/2*‖x‖^2); fun_prop
  have hi : Integrable (fun x=>exp (-W x)) volume := quadratic_integrable one_pos
  let : IsProbabilityMeasure q := inferInstanceAs (IsProbabilityMeasure (stdGaussian E))
  let K := fun a=>klDiv (κ a) q
  let F := fun t a=>klDiv (heatLaw (κ a) t) (heatLaw q t)
  let R := fun t a=>-(relativeFisher (κ a) q t)/2
  have Kmeas : Measurable K := Kernel.measurable_klDiv κ (Kernel.const A q)
  have chain0 : klDiv (μ ⊗ₘ κ) (ν.prod q)=klDiv μ ν+∫⁻a,K a ∂μ := by
    rw [←Measure.compProd_const,klDiv_compProd_eq_add_lintegral]
    rfl
  have hf0 : klDiv μ ν+(∫⁻a,K a ∂μ)≠⊤ := by rw [←chain0]; exact hinit
  have hKfin := ENNReal.add_ne_top.mp hf0
  have hside : klDiv μ ν≠⊤ := hKfin.1
  have hpool : (∫⁻a,K a ∂μ)≠⊤ := hKfin.2
  have hK : ∀ᵐa∂μ,K a≠⊤ := (ae_lt_top Kmeas hpool).mono (fun _ h=>h.ne)
  have hKi := integrable_toReal_of_lintegral_ne_top Kmeas.aemeasurable hpool
  have fm (t : ℝ) : Measurable (F t) := by
    let η := Kernel.const A (heatLaw q t)
    let : IsProbabilityMeasure (heatLaw q t) := isProbabilityMeasure_heatLaw q t
    have h := Kernel.measurable_klDiv (heatKernel t ∘ₖ κ) η
    simpa only [F,heatKernel_comp_apply,η,Kernel.const_apply] using h
  have bound (t : ℝ) (a : A) : F t a≤K a := heatLaw_klDiv_le _ _ t
  have fp (t : ℝ) : (∫⁻a,F t a ∂μ)≠⊤ := ne_of_lt ((lintegral_mono (bound t)).trans_lt hpool.lt_top)
  have fin (t : ℝ) : ∀ᵐa∂μ,F t a<⊤ := ae_lt_top (fm t) (fp t)
  have chain (t : ℝ) : H t=klDiv μ ν+∫⁻a,F t a ∂μ := by
    let : IsProbabilityMeasure (heatLaw q t) := isProbabilityMeasure_heatLaw q t
    change klDiv (heatJoint μ κ t) (ν.prod (heatLaw q t))=_
    rw [heatJoint_eq_compProd,←Measure.compProd_const,klDiv_compProd_eq_add_lintegral]
    simp only [Kernel.const_apply,heatKernel_comp_apply,F]
  have eqr (t : ℝ) : (H t).toReal=(klDiv μ ν).toReal+∫a,(F t a).toReal ∂μ := by
    rw [chain,ENNReal.toReal_add hside (fp t),integral_toReal (fm t).aemeasurable (fin t)]
  have hcv : StrongConvexOn univ 0 W := (quadratic_strongConvex (E:=E) 1).mono zero_le_one
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨α,hα,hE⟩ := ExponentialSquareMoment.of_gaussian (stdGaussian E)
  have ex : Integrable (fun x=>exp (α*‖x-(0:E)‖^2)) q := by simpa using hE
  have hd (a : A) (hk : K a≠⊤) {t : ℝ} (ht : 0<t) :
      HasDerivAt (fun u=>(F u a).toReal) (R t a) t := by
    have h₂ := GibbsTransportAllLaws.numerator_memLp_two_of_entropy_exp_moment (κ a) q hk hα 0 ex
    exact (HeatTail.gaussian_relative_deBruijn_law (κ a) q h₂ IsGaussian.memLp_two_id ht).2
  have rpos (t : ℝ) (a : A) : 0≤relativeFisher (κ a) q t :=
    integral_nonneg (fun _=>sq_nonneg _)
  have rm : AEStronglyMeasurable (R v) μ := by
    apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_of_tendsto_metrizable_ae (𝓝[≠] v)
      (f:=fun t a=>((F t a).toReal-(F v a).toReal)/(t-v))
    · intro t
      exact (((fm t).ennreal_toReal.sub (fm v).ennreal_toReal).div_const _).aemeasurable
    · filter_upwards [hK] with a hk
      have eq : slope (fun t=>(F t a).toReal) v=fun t=>((F t a).toReal-(F v a).toReal)/(t-v) :=
        funext (slope_def_field _ _)
      rw [←eq]
      exact hasDerivAt_iff_tendsto_slope.mp (hd a hk hv)
  let S := Ioo (v/2) (2*v)
  have hs : S∈𝓝 v := isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩
  have hB : ∀ᵐa∂μ,∀t∈S,‖R t a‖≤(2/v)*(K a).toReal := by
    filter_upwards [hK] with a hk
    intro t ht
    have ht0 : 0<t := (half_pos hv).trans ht.1
    have hk' : klDiv (κ a) (gibbs W)≠⊤ := eqQ ▸ hk
    have h := (ct_heat_lowerOnly (κ a) hW hi (le_refl 0) hcv ht0 hk').2
    rw [←eqQ] at h
    rw [observedFisher_eq_heatFisher _ _ ht0] at h
    change (1+0*t)*t/2*relativeFisher (κ a) q t≤(K a).toReal-(F t a).toReal at h
    simp only [zero_mul,add_zero,one_mul] at h
    have hle : relativeFisher (κ a) q t/2≤(K a).toReal/(v/2) := by
      apply (le_div_iff₀ (half_pos hv)).2
      nlinarith only [h, ENNReal.toReal_nonneg (a:=F t a),mul_nonneg (sub_nonneg.mpr ht.1.le) (rpos t a)]
    change ‖-(relativeFisher (κ a) q t)/2‖≤_
    rw [Real.norm_eq_abs,abs_of_nonpos (by linarith [rpos t a])]
    calc
      _=relativeFisher (κ a) q t/2 := by ring
      _≤(K a).toReal/(v/2) := hle
      _=(2/v)*(K a).toReal := by ring
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
    (F:=fun t a=>(F t a).toReal) (F':=R) hs
    (Eventually.of_forall (fun t=>(fm t).ennreal_toReal.aestronglyMeasurable))
    (integrable_toReal_of_lintegral_ne_top (fm v).aemeasurable (fp v)) rm hB
    (hKi.const_mul (2/v))
    (hK.mono (fun a hk t ht=>hd a hk ((half_pos hv).trans ht.1)))
  have ie : I=fun a=>(-2:ℝ)*R v a := by funext a; dsimp [I,R]; ring
  refine ⟨by rw [chain]; exact ENNReal.add_ne_top.mpr ⟨hside,fp v⟩,?_,?_⟩
  · rw [ie]; exact hD.1.const_mul _
  · have hRate := (hD.2.const_add (klDiv μ ν).toReal).congr_of_eventuallyEq (Eventually.of_forall eqr)
    apply hRate.congr_deriv
    rw [ie,integral_const_mul]
    ring

end
end ColdStartV13.V0903RetainedHeat
#print axioms ColdStartV13.V0903RetainedHeat.actual
