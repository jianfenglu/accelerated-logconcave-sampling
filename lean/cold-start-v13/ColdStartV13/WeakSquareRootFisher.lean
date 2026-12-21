import ColdStartV13.WeakGibbsLogSobolev

/-! Canonical relative entropy and Fisher energy for weak square-root densities. -/
namespace ColdStartV13.WeakSquareRootFisher
open MeasureTheory Filter Set InformationTheory ProbabilityTheory
open ColdStartV13.SobolevConvolutionL2 ColdStartV13.WeakSquareRootMollifier
open ColdStartV13.WeightedCompactSobolev ColdStartV13.WeakGibbsLogSobolev
open ColdStartV13.GibbsCurvature ColdStartV13.GibbsMode
open ColdStartV13.GibbsSquareRootLogSobolev ColdStartV13.WeightedGibbsEntropy
open scoped ENNReal Topology ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fisher energy of the distributional square root. It agrees with the
pointwise log-score formula on the C¹ nonnegative square-root domain. -/
def weakRootFisher (q : Measure E) (D : E → E →L[ℝ] ℝ) : ℝ≥0∞ :=
  4 * energy q D

omit [BorelSpace E] in
private theorem root_entropy_eq_actual_kl (q : Measure E) [IsProbabilityMeasure q]
    {f : E → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 q)
    (hmass : ∫ x, f x^2 ∂q = 1)
    (he : Integrable (fun x => f x^2 * Real.log (f x^2)) q) :
    let p := squareRootDensityLaw q f
    IsProbabilityMeasure p ∧ klDiv p q ≠ ⊤ ∧
      (klDiv p q).toReal = weightEntropy q (fun x => f x^2) := by
  let z := fun x => ENNReal.ofReal (f x^2)
  let p := squareRootDensityLaw q f
  have hz : Measurable z := (hf.pow_const 2).ennreal_ofReal
  have hzt (x : E) : z x ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc (x : E) : (z x).toReal = f x^2 := ENNReal.toReal_ofReal (sq_nonneg _)
  let : IsProbabilityMeasure p := ⟨by
    change q.withDensity z univ = 1
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf2.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _),hmass]
    simp⟩
  have hap : p ≪ q := withDensity_absolutelyContinuous q z
  have hll : llr p q =ᵐ[p] fun x => Real.log (f x^2) := by
    have hr := hap.ae_le (Measure.rnDeriv_withDensity q hz)
    filter_upwards [hr] with x hx
    change Real.log (((q.withDensity z).rnDeriv q x).toReal) = Real.log (f x^2)
    rw [hx,hc]
  have hi : Integrable (fun x => Real.log (f x^2)) p := by
    change Integrable _ (q.withDensity z)
    apply (integrable_withDensity_iff_integrable_smul₀' hz.aemeasurable
      (Eventually.of_forall fun x => lt_top_iff_ne_top.mpr (hzt x))).2
    simpa only [hc,smul_eq_mul] using he
  refine ⟨inferInstance,klDiv_ne_top hap (hi.congr hll.symm),?_⟩
  rw [toReal_klDiv_of_measure_eq hap (by rw [measure_univ,measure_univ]),
      integral_congr_ae hll,weightEntropy,hmass,Real.log_one,mul_zero,sub_zero]
  change (∫ x, Real.log (f x^2) ∂(q.withDensity z)) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hz.aemeasurable
    (Eventually.of_forall fun x => lt_top_iff_ne_top.mpr (hzt x))]
  simp only [hc,smul_eq_mul]

/-- Canonical KL of a normalized square root is bounded by its genuine
weak Dirichlet energy, with no smoothness assumption on the root.
Its measurable representative is chosen internally; zeroes are permitted. -/
theorem gibbs_kl_weak_squareRootDensity [Nontrivial E] {W f : E → ℝ}
    {D : E → E →L[ℝ] ℝ} {m : ℝ} (hm : 0 < m)
    (hW : Continuous W) (hsc : StrongConvexOn univ m W) (hD : HasWeakFDeriv f D)
    (hf2 : MemLp f 2 (gibbs W)) (hD2 : MemLp D 2 (gibbs W))
    (hmass : ∫ x, f x^2 ∂(gibbs W) = 1) :
    let p := squareRootDensityLaw (gibbs W) f
    IsProbabilityMeasure p ∧ klDiv p (gibbs W) ≠ ⊤ ∧
      klDiv p (gibbs W) ≤ ENNReal.ofReal (1/(2*m))*weakRootFisher (gibbs W) D := by
  let q := gibbs W
  obtain ⟨y,hy⟩ := exists_strongConvexMode hm hW hsc
  have hi := gibbs_integrable_of_mode hm hsc hW y hy
  let : IsProbabilityMeasure q := gibbs_probability hi
  let u := hf2.aestronglyMeasurable.mk f
  have hau : f =ᵐ[q] u := hf2.aestronglyMeasurable.ae_eq_mk
  have hu : Measurable u := hf2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let w : E → ℝ := fun x => Real.exp (-W x)/(∫ z, Real.exp (-W z))
  have hqw : q = weightedHaar w := rfl
  have hac : (volume : Measure E) ≪ q := by
    rw [hqw]
    exact haar_ac_weightedHaar (hW.neg.rexp.div_const _)
      (fun x => div_pos (Real.exp_pos _) (integral_exp_pos hi))
  have hu2 : MemLp u 2 q := (memLp_congr_ae hau).1 hf2
  have hD' := hD.congr (hac.ae_le hau) EventuallyEq.rfl
  have hUpow : (fun x => f x^2) =ᵐ[q] (fun x => u x^2) :=
    hau.mono (fun x hx => congrArg (fun t : ℝ => t^2) hx)
  have hmassu : (∫ x, u x^2 ∂q) = 1 := by
    rw [← integral_congr_ae hUpow]
    exact hmass
  obtain ⟨he,hb⟩ := gibbs_weak_density_logSobolev hm hW hsc hD' hu2 hD2
  obtain ⟨hPu,hK,heK⟩ := root_entropy_eq_actual_kl q hu hu2 hmassu he
  have hpq : squareRootDensityLaw q f = squareRootDensityLaw q u :=
    withDensity_congr_ae (hUpow.mono fun x hx => congrArg ENNReal.ofReal hx)
  change IsProbabilityMeasure (squareRootDensityLaw q f) ∧
    klDiv (squareRootDensityLaw q f) q ≠ ⊤ ∧
    klDiv (squareRootDensityLaw q f) q ≤ ENNReal.ofReal (1/(2*m))*weakRootFisher q D
  rw [hpq]
  refine ⟨hPu,hK,?_⟩
  have hI : Integrable (fun x => ‖D x‖^2) q :=
    (memLp_two_iff_integrable_sq_norm hD2.aestronglyMeasurable).1 hD2
  rw [← ENNReal.ofReal_toReal hK,heK,weakRootFisher,energy,
    ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => sq_nonneg _),
    show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hb.trans_eq (by ring))

/-- Nonnegative canonical square root of an actual relative RN density. -/
def canonicalRoot (p q : Measure E) (x : E) : ℝ := Real.sqrt ((p.rnDeriv q x).toReal)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem canonicalRoot_probability {p q : Measure E} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hpq : p ≪ q) :
    MemLp (canonicalRoot p q) 2 q ∧
      (∫ x, canonicalRoot p q x^2 ∂q) = 1 ∧ squareRootDensityLaw q (canonicalRoot p q) = p := by
  have hm : Measurable (canonicalRoot p q) :=
    Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv p q).ennreal_toReal
  have hsq (x : E) : canonicalRoot p q x^2 = (p.rnDeriv q x).toReal :=
    Real.sq_sqrt ENNReal.toReal_nonneg
  refine ⟨?_,?_,?_⟩
  · refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ?_
    simpa only [Real.norm_eq_abs,sq_abs,hsq] using
      (Measure.integrable_toReal_rnDeriv (μ := p) (ν := q))
  · simp_rw [hsq]
    rw [Measure.integral_toReal_rnDeriv hpq,probReal_univ]
  · unfold squareRootDensityLaw
    simp_rw [hsq]
    rw [withDensity_congr_ae ((Measure.rnDeriv_ne_top p q).mono fun x hx =>
      ENNReal.ofReal_toReal hx),Measure.withDensity_rnDeriv_eq p q hpq]

/-- The actual KL of an arbitrary probability p absolutely continuous
against Gibbs, in terms of the derivative of its canonical RN square root. -/
theorem gibbs_kl_canonical_squareRoot [Nontrivial E] {p : Measure E}
    [IsProbabilityMeasure p] {W : E → ℝ} {D : E → E →L[ℝ] ℝ} {m : ℝ}
    (hm : 0 < m) (hW : Continuous W) (hsc : StrongConvexOn univ m W)
    (hpq : p ≪ gibbs W) (hD : HasWeakFDeriv (canonicalRoot p (gibbs W)) D)
    (hD2 : MemLp D 2 (gibbs W)) :
    klDiv p (gibbs W) ≠ ⊤ ∧
      klDiv p (gibbs W) ≤ ENNReal.ofReal (1/(2*m))*weakRootFisher (gibbs W) D := by
  obtain ⟨y,hy⟩ := exists_strongConvexMode hm hW hsc
  let : IsProbabilityMeasure (gibbs W) :=
    gibbs_probability (gibbs_integrable_of_mode hm hsc hW y hy)
  obtain ⟨hf2,hmass,hp⟩ := canonicalRoot_probability hpq
  have h := gibbs_kl_weak_squareRootDensity hm hW hsc hD hf2 hD2 hmass
  dsimp only at h
  rw [hp] at h
  exact h.2

end
end ColdStartV13.WeakSquareRootFisher
