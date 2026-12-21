import ColdStartV13.VisitJointPhaseDensityPullback

/-! Exact nonlinear density transport on actual chart coordinates, and
the polynomial growth of the resulting score in terms of chart
growth and the tested log-Jacobian derivative. The Jacobian is not a
new density assumption; it is the actual determinant of the inverse. -/
namespace ColdStartV13.VisitTransportedDensityRatio
open MeasureTheory Set
open ColdStartV13.VisitJointPhaseDensityPullback ColdStartV13.RelativeDeBruijn
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem actual_density_map_inverse_chart (μ : Measure E) [μ.IsAddHaarMeasure]
    (T : E ≃ᵐ E) (D : E → E →L[ℝ] E)
    (hT : ∀ x, HasFDerivAt T (D x) x)
    (hDet : Measurable (fun x => |(D x).det|))
    (p : E → ℝ) (hp : Measurable p) :
    (densityLaw μ p).map T.symm = densityLaw μ (fun x => |(D x).det| * p (T x)) := by
  let J : E → ℝ≥0∞ := fun x => ENNReal.ofReal |(D x).det|
  let g : E → ℝ≥0∞ := fun x => ENNReal.ofReal (p x)
  have hJ : Measurable J := hDet.ennreal_ofReal
  have hg : Measurable g := hp.ennreal_ofReal
  have hVol := map_withDensity_abs_det_fderiv_eq_addHaar μ (s:=univ)
    MeasurableSet.univ.nullMeasurableSet (fun x _ => (hT x).hasFDerivWithinAt) T.injective.injOn
  have hImage : Set.image (fun x : E => T x) univ = univ := by
    ext y
    simp only [mem_image, mem_univ, true_and, iff_true]
    exact T.surjective y
  have hVolume : (μ.withDensity J).map T = μ := by
    simpa only [hImage, Measure.restrict_univ] using hVol
  have hd : densityLaw μ (fun x => |(D x).det| * p (T x)) =
      (μ.withDensity J).withDensity (g ∘ T) := by
    ext s hs
    rw [densityLaw, withDensity_apply _ hs, withDensity_apply _ hs, restrict_withDensity hs,
      lintegral_withDensity_eq_lintegral_mul _ hJ (hg.comp T.measurable)]
    apply lintegral_congr fun x => ?_
    exact ENNReal.ofReal_mul (abs_nonneg _)
  have hmap : (densityLaw μ (fun x => |(D x).det| * p (T x))).map T = densityLaw μ p := by
    rw [hd, map_density_pullback _ T.measurable hg, hVolume]
    rfl
  have he := congrArg (Measure.map T.symm) hmap
  rw [Measure.map_map T.symm.measurable T.measurable] at he
  have hId : (T.symm : E → E) ∘ T = id := funext T.symm_apply_apply
  simpa [hId] using he.symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Quantitative two-term derivative estimate for a positive density
pulled through a differentiable chart. In an actual pushforward, `J`
is supplied by `actual_density_map_inverse_chart`. -/
theorem density_chart_derivative_ratio
    (T : E → E) (DT : E → E →L[ℝ] E) (hT : ∀ x, HasFDerivAt T (DT x) x)
    (p J : E → ℝ) (hp : Differentiable ℝ p) (hJ : Differentiable ℝ J)
    (hPos : ∀ x, 0 ≤ p x) (hJPos : ∀ x, 0 ≤ J x)
    {K A C B : ℝ} (_hK : 0 ≤ K) (hA : 0 ≤ A) (hC : 0 ≤ C) (_hB : 0 ≤ B)
    (n : ℕ)
    (hDT : ∀ x, ‖DT x‖ ≤ K) (hGrowth : ∀ x, ‖T x‖ ≤ A*(1+‖x‖))
    (hP : ∀ x, ‖fderiv ℝ p x‖ ≤ C*(1+‖x‖)*p x)
    (hJRatio : ∀ x, ‖fderiv ℝ J x‖ ≤ B*(1+‖x‖)^n*J x) :
    let f := fun x => J x*p (T x)
    ∀ x, ‖fderiv ℝ f x‖ ≤
      (B*(1+‖x‖)^n+C*K*(1+A)*(1+‖x‖))*f x := by
  intro f x
  have hd := ((hJ x).hasFDerivAt.mul ((hp (T x)).hasFDerivAt.comp x (hT x))).fderiv
  change fderiv ℝ f x = _ at hd
  have hTg : 1+‖T x‖ ≤ (1+A)*(1+‖x‖) := by
    have hh := hGrowth x
    nlinarith only [hh,norm_nonneg x]
  have hQ : ‖(fderiv ℝ p (T x)).comp (DT x)‖ ≤
      (C*((1+A)*(1+‖x‖))*p (T x))*K := by
    have hh := (hP (T x)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTg hC) (hPos _))
    have hx := hPos (T x)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hh (hDT x) (norm_nonneg _) (by positivity))
  rw [hd]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,Function.comp_apply, Real.norm_of_nonneg (hPos (T x)),
    Real.norm_of_nonneg (hJPos x)]
  calc
    _ ≤ J x*((C*((1+A)*(1+‖x‖))*p (T x))*K) + p (T x)*(B*(1+‖x‖)^n*J x) :=
      add_le_add (mul_le_mul_of_nonneg_left hQ (hJPos _))
        (mul_le_mul_of_nonneg_left (hJRatio x) (hPos _))
    _ = _ := by dsimp [f]; ring

end
end ColdStartV13.VisitTransportedDensityRatio
#print axioms ColdStartV13.VisitTransportedDensityRatio.actual_density_map_inverse_chart
#print axioms ColdStartV13.VisitTransportedDensityRatio.density_chart_derivative_ratio
