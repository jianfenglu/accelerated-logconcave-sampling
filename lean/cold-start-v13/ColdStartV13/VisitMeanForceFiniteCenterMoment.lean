import ColdStartV13.KineticVarianceModulus

namespace ColdStartV13.VisitMeanForceFiniteCenterMoment
open MeasureTheory ProbabilityTheory
open ColdStartV13.TransportFromLSI
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {E A : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace A]

private def moment (μ : Measure E) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂μ

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem sq_norm_add (x y : E) : ‖y‖^2≤2*‖x‖^2+4*halfQuadraticCost x y := by
  have h : ‖y‖≤‖x‖+‖x-y‖ := by
    calc
      ‖y‖=‖x+(y-x)‖ := by congr 1; abel
      _≤‖x‖+‖y-x‖ := norm_add_le _ _
      _=‖x‖+‖x-y‖ := by rw [norm_sub_rev y x]
  have H := pow_le_pow_left₀ (norm_nonneg y) h 2
  unfold halfQuadraticCost
  nlinarith only [H,sq_nonneg (‖x‖-‖x-y‖)]

/-- Finite moments transfer to the other end of any actual coupling.
Its estimator may be arbitrary; no pointwise uniform Gaussian source
or measurable choice of optimal plan is required. -/
private theorem pair (π : Measure (E×E)) :
    moment π.snd≤2*moment π.fst+4*(∫⁻ z,ENNReal.ofReal (halfQuadraticCost z.1 z.2) ∂π) := by
  let f := fun x : E=>ENNReal.ofReal (‖x‖^2)
  let c := fun z : E×E=>ENNReal.ofReal (halfQuadraticCost z.1 z.2)
  have hf : Measurable f := by unfold f;fun_prop
  have hc : Measurable c := by unfold c halfQuadraticCost;fun_prop
  let U := f ∘ (Prod.fst : E×E→E)
  change (∫⁻ x,f x ∂π.map Prod.snd)≤2*(∫⁻ x,f x ∂π.map Prod.fst)+4*∫⁻ z,c z ∂π
  rw [lintegral_map hf measurable_snd,lintegral_map hf measurable_fst]
  change (∫⁻ z:E×E,f z.2 ∂π)≤2*(∫⁻ z,U z ∂π)+4*(∫⁻ z,c z ∂π)
  rw [←lintegral_const_mul' 2 U (by simp),←lintegral_const_mul' 4 c (by simp)]
  rw [←lintegral_add_left (show Measurable (fun z:E×E=>2*U z) from (hf.comp measurable_fst).const_mul _)]
  apply lintegral_mono
  intro z
  change ENNReal.ofReal (‖z.2‖^2)≤2*f z.1+4*c z
  have h := ENNReal.ofReal_le_ofReal (sq_norm_add z.1 z.2)
  rw [ENNReal.ofReal_add (by positivity) (by unfold halfQuadraticCost;positivity),
    ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),
    ENNReal.ofReal_mul (by norm_num : 0≤(4:ℝ))] at h
  simpa only [ENNReal.ofReal_ofNat,f,c] using h

private theorem local_moment (p q : Measure E) (e : ℝ≥0∞) (he : e≠⊤)
    (h : primalHalfW2Sq p q≤e) : moment q≤2*moment p+4*(e+1) := by
  have hlt : primalHalfW2Sq p q<e+1 := h.trans_lt (ENNReal.lt_add_right he (by simp))
  obtain ⟨J,hJ⟩ := iInf_lt_iff.mp hlt
  rcases J with ⟨J,h₀,h₁⟩
  have hB := pair J
  rw [h₀,h₁] at hB
  exact hB.trans (add_le_add le_rfl (mul_le_mul' le_rfl hJ.le))

omit [SecondCountableTopology E] in
private theorem moment_comp (μ : Measure A) [IsProbabilityMeasure μ] (K : Kernel A E)
    [IsMarkovKernel K] :
    moment (K ∘ₘ μ)=∫⁻ x,moment (K x) ∂μ := by
  let f := fun x : E=>ENNReal.ofReal (‖x‖^2)
  have hf : Measurable f := by unfold f; fun_prop
  change (∫⁻ z,f z ∂(K ∘ₘ μ))=_
  rw [←Measure.snd_compProd,Measure.snd,lintegral_map hf measurable_snd]
  exact Measure.lintegral_compProd (hf.comp measurable_snd)

/-- The finite fitted root/local prices supply the moments of mixed
reference kernels needed by exact Kantorovich duality. The only assumed
mixed second moment is for the actual fitted row law, which is a
Lipschitz image of its native Gaussian tape. -/
theorem actual (μ : Measure A) [IsProbabilityMeasure μ] (S K : Kernel A E)
    [IsMarkovKernel S] [IsMarkovKernel K] (e : ℝ≥0∞) (he : e≠⊤)
    (hS : MemLp id 2 (S ∘ₘ μ)) (h : ∀x,primalHalfW2Sq (S x) (K x)≤e) :
    MemLp id 2 (K ∘ₘ μ) := by
  let f := fun x : E=>‖x‖^2
  have hf : Measurable f := by unfold f;fun_prop
  have hfA (p : Measure E) : AEStronglyMeasurable f p := hf.aestronglyMeasurable
  have hI : Integrable f (S ∘ₘ μ) := hS.integrable_norm_pow' (p:=2)
  have hSM : moment (S ∘ₘ μ)≠⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable (hfA _) (Filter.Eventually.of_forall fun x=>sq_nonneg ‖x‖)).mpr hI
  have hm : Measurable (fun x:A=>moment (S x)) := by
    unfold moment
    exact (hf.ennreal_ofReal.comp measurable_snd).lintegral_kernel_prod_right' (κ:=S)
  have hL : moment (K ∘ₘ μ)≤2*moment (S ∘ₘ μ)+4*(e+1) := by
    let a : A→ℝ≥0∞ := fun x=>moment (S x)
    let b : A→ℝ≥0∞ := fun _=>4*(e+1)
    rw [moment_comp μ K,moment_comp μ S]
    change (∫⁻ x,moment (K x) ∂μ)≤2*(∫⁻ x,a x ∂μ)+4*(e+1)
    rw [←lintegral_const_mul' 2 a (by simp)]
    have hb : (∫⁻ x,b x ∂μ)=4*(e+1) := by simp [b]
    rw [←hb,←lintegral_add_left (show Measurable (fun x=>2*a x) from hm.const_mul _)]
    exact lintegral_mono (fun x:A=>local_moment (S x) (K x) e he (h x))
  have hKM : moment (K ∘ₘ μ)≠⊤ := ne_top_of_le_ne_top (by finiteness) hL
  have hKI : Integrable f (K ∘ₘ μ) :=
    (lintegral_ofReal_ne_top_iff_integrable (hfA _) (Filter.Eventually.of_forall fun x=>sq_nonneg ‖x‖)).mp hKM
  exact (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr hKI
end
end ColdStartV13.VisitMeanForceFiniteCenterMoment
#print axioms ColdStartV13.VisitMeanForceFiniteCenterMoment.actual
