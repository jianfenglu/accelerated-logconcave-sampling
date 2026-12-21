import ColdStartV13.V13PosteriorTransport
import ColdStartV13.PosteriorMoments
import ColdStartV13.GaussianObservationTwo

/-! V13 §4: the exact posterior center channel is nonexpansive. The
same fresh Gaussian is used in the coupling, so its contribution
cancels even though the two latent posterior laws differ. -/
namespace ColdStartV13.VisitCenterWasserstein

open MeasureTheory ProbabilityTheory GaussianConvolution
open ColdStartV13.TransportFromLSI ColdStartV13.V13PosteriorTransport
open ColdStartV13.GaussianObservationTwo
open scoped ENNReal

noncomputable section

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def blend (t σ : ℝ) (x a z : E) : E := (1-t) • x+t • a+σ • z

def blendLaw (t σ : ℝ) (x : E) (p noise : Measure E) : Measure E :=
  (p.prod noise).map (fun az => blend t σ x az.1 az.2)

theorem measurable_blend (t σ : ℝ) (x : E) :
    Measurable (fun az : E×E => blend t σ x az.1 az.2) := by
  unfold blend
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem blend_cost (x y a b z : E) {t : ℝ} (ht : 0≤t) (ht1 : t≤1) (σ : ℝ) :
    halfQuadraticCost (blend t σ x a z) (blend t σ y b z) ≤
      (1-t)*halfQuadraticCost x y+t*halfQuadraticCost a b := by
  have h : blend t σ x a z-blend t σ y b z = (1-t) • (x-y)+t • (a-b) := by
    simp only [blend,smul_sub]
    abel
  have ht' : 0≤1-t := sub_nonneg.mpr ht1
  have hnorm : ‖(1-t) • (x-y)+t • (a-b)‖ ≤ (1-t)*‖x-y‖+t*‖a-b‖ := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg ht'] using
      norm_add_le ((1-t) • (x-y)) (t • (a-b))
  have hx := mul_nonneg (mul_nonneg ht ht') (sq_nonneg (‖x-y‖-‖a-b‖))
  unfold halfQuadraticCost
  rw [h]
  calc
    _ ≤ (((1-t)*‖x-y‖+t*‖a-b‖)^2)/2 := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (by norm_num)
    _ ≤ _ := by nlinarith only [hx]

theorem blend_wasserstein (p q noise : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure noise]
    (x y : E) {t : ℝ} (ht : 0≤t) (ht1 : t≤1) (σ : ℝ) :
    primalHalfW2Sq (blendLaw t σ x p noise) (blendLaw t σ y q noise) ≤
      ENNReal.ofReal ((1-t)*halfQuadraticCost x y)+ENNReal.ofReal t*primalHalfW2Sq p q := by
  let Couple := {π : Measure (E×E) // π.fst=p ∧ π.snd=q}
  have nC : Nonempty Couple :=
    ⟨⟨p.prod q, ⟨by simp [Measure.fst], by simp [Measure.snd]⟩⟩⟩
  let := nC
  let C := fun z : E×E => ENNReal.ofReal (halfQuadraticCost z.1 z.2)
  have hC : Measurable C := by unfold C halfQuadraticCost; fun_prop
  let c := ENNReal.ofReal ((1-t)*halfQuadraticCost x y)
  let F : (E×E)×E → E×E :=
    fun z => (blend t σ x z.1.1 z.2,blend t σ y z.1.2 z.2)
  have hF : Measurable F := by unfold F blend; fun_prop
  change primalHalfW2Sq _ _ ≤ c+ENNReal.ofReal t*(⨅ π : Couple, ∫⁻ z, C z ∂π.1)
  rw [ENNReal.mul_iInf (by simp),ENNReal.add_iInf]
  apply le_iInf
  intro π
  have hπu : π.1 Set.univ = 1 := by
    have h := congrArg (fun m : Measure E => m Set.univ) π.2.1
    change π.1.map Prod.fst Set.univ = _ at h
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,measure_univ] using h
  let : IsProbabilityMeasure π.1 := isProbabilityMeasure_iff.mpr hπu
  let Yx := fun az : E×E => blend t σ x az.1 az.2
  let Yy := fun az : E×E => blend t σ y az.1 az.2
  let ξ := (π.1.prod noise).map F
  have hf : ξ.fst=blendLaw t σ x p noise := by
    change ((π.1.prod noise).map F).map Prod.fst = (p.prod noise).map Yx
    rw [Measure.map_map measurable_fst hF]
    change (π.1.prod noise).map (Yx ∘ Prod.map Prod.fst id) = _
    rw [← Measure.map_map (measurable_blend t σ x) (measurable_fst.prodMap measurable_id),
      ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id]
    change (π.1.fst.prod noise).map Yx = _
    rw [π.2.1]
  have hs : ξ.snd=blendLaw t σ y q noise := by
    change ((π.1.prod noise).map F).map Prod.snd = (q.prod noise).map Yy
    rw [Measure.map_map measurable_snd hF]
    change (π.1.prod noise).map (Yy ∘ Prod.map Prod.snd id) = _
    rw [← Measure.map_map (measurable_blend t σ y) (measurable_snd.prodMap measurable_id),
      ← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_id]
    change (π.1.snd.prod noise).map Yy = _
    rw [π.2.2]
  have hx : 0≤ (1-t)*halfQuadraticCost x y :=
    mul_nonneg (sub_nonneg.mpr ht1) (by unfold halfQuadraticCost; positivity)
  have hInt : (∫⁻ z : (E×E)×E, C z.1 ∂(π.1.prod noise)) = ∫⁻ z, C z ∂π.1 := by
    rw [← lintegral_map hC measurable_fst, Measure.map_fst_prod,measure_univ,one_smul]
  calc
    primalHalfW2Sq _ _ ≤ ∫⁻ z, C z ∂ξ := by
      exact iInf_le (fun γ : {m : Measure (E×E) // m.fst=blendLaw t σ x p noise ∧
        m.snd=blendLaw t σ y q noise} => ∫⁻ z, C z ∂γ.1) ⟨ξ,hf,hs⟩
    _ = ∫⁻ z, C (F z) ∂(π.1.prod noise) := lintegral_map hC hF
    _ ≤ ∫⁻ z, c+ENNReal.ofReal t*C z.1 ∂(π.1.prod noise) := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal _ ≤ ENNReal.ofReal ((1-t)*halfQuadraticCost x y) +
        ENNReal.ofReal t*ENNReal.ofReal (halfQuadraticCost z.1.1 z.1.2)
      rw [← ENNReal.ofReal_mul ht,← ENNReal.ofReal_add hx
        (mul_nonneg ht (by unfold halfQuadraticCost; positivity))]
      exact ENNReal.ofReal_le_ofReal (blend_cost x y z.1.1 z.1.2 z.2 ht ht1 σ)
    _ = c+ENNReal.ofReal t * (∫⁻ z, C z ∂π.1) := by
      have hm : Measurable (fun z : (E×E)×E => C z.1) := hC.comp measurable_fst
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
        lintegral_const_mul _ hm,hInt]

theorem blend_nonexpansive (p q noise : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure noise]
    (x y : E) {t : ℝ} (ht : 0≤t) (ht1 : t≤1) (σ : ℝ)
    (h : primalHalfW2Sq p q ≤ ENNReal.ofReal (halfQuadraticCost x y)) :
    primalHalfW2Sq (blendLaw t σ x p noise) (blendLaw t σ y q noise) ≤
      ENNReal.ofReal (halfQuadraticCost x y) := by
  have hc : 0≤halfQuadraticCost x y := by unfold halfQuadraticCost; positivity
  have hAdd : ENNReal.ofReal ((1-t)*halfQuadraticCost x y)+
      ENNReal.ofReal t*primalHalfW2Sq p q ≤ ENNReal.ofReal ((1-t)*halfQuadraticCost x y)+
      ENNReal.ofReal t*ENNReal.ofReal (halfQuadraticCost x y) := by
    gcongr
  refine (blend_wasserstein p q noise x y ht ht1 σ).trans (hAdd.trans_eq ?_)
  rw [← ENNReal.ofReal_mul ht,← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ht1) hc) (mul_nonneg ht hc)]
  congr 1
  ring

end Abstract

section Source

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

def centerChannel (p : Measure E) (x : E) (r t : ℝ) : Measure E :=
  blendLaw t (r*Real.sqrt (t*(1-t))) x (posterior p r x) (stdGaussian E)

theorem center_channel_nonexpansive {U : E → ℝ} {κ a r t : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (ht : 0≤t) (ht1 : t≤1)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀≤U x) (x y : E) :
    let p := ColdStartV13.GibbsCurvature.gibbs (ColdStartV13.GibbsCurvature.scaledPotential U a)
    primalHalfW2Sq (centerChannel p x r t) (centerChannel p y r t) ≤
      ENNReal.ofReal (halfQuadraticCost x y) := by
  intro p
  open ColdStartV13.GibbsCurvature in
  have hp : IsProbabilityMeasure p :=
    gibbs_probability (scaled_integrable ha (gibbs_integrable_of_mode (by positivity : 0<κ⁻¹)
      hsc hd.continuous x₀ hmode))
  let := hp
  let := (ColdStartV13.PosteriorMoments.position_memLp p hr x).1
  let := (ColdStartV13.PosteriorMoments.position_memLp p hr y).1
  have hW := v13_posterior_transport_nonexpansion hk ha hr hr1 hsc hd hLip x₀ hmode x y
  exact blend_nonexpansive (posterior p r x) (posterior p r y) (stdGaussian E) x y ht ht1 _
    (hW.1.trans hW.2)

end Source
end
end ColdStartV13.VisitCenterWasserstein
