import ColdStartV13.GibbsSquareRootLogSobolev
import ColdStartV13.HeatPosteriorUpper

/-!
# Upper heat dissipation for a genuine square-root likelihood

The common Gaussian likelihood cancels even when the input density has
zeroes. Relative score equality is asserted only on the true numerator
posterior, which assigns zero mass to that zero set. No position moments
are assumed, and the reference need have only nonnegative lower curvature.
-/

namespace ColdStartV13.HeatSquareRootUpper

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.HeatPosteriorUpper
open ColdStartV13.GibbsSquareRootLogSobolev ColdStartV13.HeatTail
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem memLp_two_tilt_le_one {F : Type*} [NormedAddCommGroup F]
    {q : Measure E} {ell : E → ℝ} (hEll : Continuous ell) (hL : ∀ x, ell x ≤ 0)
    (hInt : Integrable (fun x => Real.exp (ell x)) q)
    {f : E → F} (hF : Continuous f) (hf : MemLp f 2 q) :
    MemLp f 2 (q.tilted ell) := by
  refine (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).2 ?_
  apply (integrable_tilted_iff hInt _).2
  have hi := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hf
  refine hi.mono' (hEll.rexp.mul (hF.norm.pow 2)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [smul_eq_mul,Real.norm_of_nonneg (by positivity)]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (hL x)) (sq_nonneg (‖f x‖))

/-- Both normalized tilted laws and their genuine relative score, for a
nonnegative continuous C¹ square root. This measure identity is not an
identity between densities at points of undefined normalization. -/
theorem common_tilt_squareRoot {q : Measure E} [IsProbabilityMeasure q]
    {f ell : E → ℝ} (hf : ContDiff ℝ 1 f) (hf0 : ∀ x, 0 ≤ f x)
    (hf2 : MemLp f 2 q) (hDf2 : MemLp (fderiv ℝ f) 2 q)
    (hEll : Continuous ell) (hL : ∀ x, ell x ≤ 0)
    [IsProbabilityMeasure (squareRootDensityLaw q f)] :
    ∃ g : E → ℝ, ContDiff ℝ 1 g ∧ (∀ x, 0 ≤ g x) ∧
      MemLp g 2 (q.tilted ell) ∧ MemLp (fderiv ℝ g) 2 (q.tilted ell) ∧
      (∫ x, g x^2 ∂(q.tilted ell)) = 1 ∧
      (squareRootDensityLaw q f).tilted ell = squareRootDensityLaw (q.tilted ell) g ∧
      fderiv ℝ (fun z => Real.log (g z^2)) =ᵐ[(squareRootDensityLaw q f).tilted ell]
        fderiv ℝ (fun z => Real.log (f z^2)) := by
  let p := squareRootDensityLaw q f
  let P := p.tilted ell
  let Q := q.tilted ell
  let kp := ∫ x, Real.exp (ell x) ∂p
  let kq := ∫ x, Real.exp (ell x) ∂q
  let z := kp/kq
  let g := fun x => f x/(Real.sqrt z)
  let w := fun x => ENNReal.ofReal (f x^2)
  have hBp (x : E) : ‖Real.exp (ell x)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (hL x)
  have hIp : Integrable (fun x => Real.exp (ell x)) p :=
    Integrable.of_bound hEll.rexp.aestronglyMeasurable _ (Eventually.of_forall hBp)
  have hIq : Integrable (fun x => Real.exp (ell x)) q :=
    Integrable.of_bound hEll.rexp.aestronglyMeasurable _ (Eventually.of_forall hBp)
  have hkp : 0 < kp := integral_exp_pos hIp
  have hkq : 0 < kq := integral_exp_pos hIq
  have hz : 0 < z := div_pos hkp hkq
  have hw : Measurable w := (hf.continuous.pow 2).measurable.ennreal_ofReal
  have hg : ContDiff ℝ 1 g := hf.div_const _
  have hgD (x : E) : fderiv ℝ g x = (Real.sqrt z)⁻¹ • fderiv ℝ f x := by
    have hd := (hf.differentiable one_ne_zero x).hasFDerivAt.const_smul (Real.sqrt z)⁻¹
    have hg' : (Real.sqrt z)⁻¹ • f = g := by
      funext x
      change (Real.sqrt z)⁻¹*f x = f x/Real.sqrt z
      ring
    rw [hg'] at hd
    exact hd.fderiv
  have hgF2 : MemLp g 2 Q := by
    simpa only [g,div_eq_mul_inv] using
      (memLp_two_tilt_le_one hEll hL hIq hf.continuous hf2).mul_const (Real.sqrt z)⁻¹
  have hgD2 : MemLp (fderiv ℝ g) 2 Q := by
    rw [funext hgD]
    change MemLp ((Real.sqrt z)⁻¹ • fderiv ℝ f) 2 Q
    have hBase : MemLp (fderiv ℝ f) 2 Q :=
      memLp_two_tilt_le_one hEll hL hIq (hf.continuous_fderiv one_ne_zero) hDf2
    exact hBase.const_smul ((Real.sqrt z)⁻¹ : ℝ)
  have hkpEq : kp = ∫ x, f x^2 * Real.exp (ell x) ∂q := by
    change (∫ x, Real.exp (ell x) ∂(q.withDensity w)) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [w,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  have hQmass : (∫ x, f x^2 ∂Q) = z := by
    change (∫ x, f x^2 ∂(q.tilted ell)) = kp/kq
    rw [integral_tilted,hkpEq,← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change Real.exp (ell x)/kq * f x^2 = f x^2 * Real.exp (ell x)/kq
      ring
  have hgsq (x : E) : g x^2 = f x^2/z := by simp only [g,div_pow,Real.sq_sqrt hz.le]
  have hmass : (∫ x, g x^2 ∂Q) = 1 := by
    simp_rw [hgsq]
    rw [integral_div,hQmass,div_self hz.ne']
  have hpQ : P = squareRootDensityLaw Q g := by
    let wp := fun x => ENNReal.ofReal (Real.exp (ell x)/kp)
    let wq := fun x => ENNReal.ofReal (Real.exp (ell x)/kq)
    let wg := fun x => ENNReal.ofReal (g x^2)
    have hwp : Measurable wp := (hEll.rexp.measurable.div_const _).ennreal_ofReal
    have hwq : Measurable wq := (hEll.rexp.measurable.div_const _).ennreal_ofReal
    have hwg : Measurable wg := (hg.continuous.pow 2).measurable.ennreal_ofReal
    change (q.withDensity w).withDensity wp = (q.withDensity wq).withDensity wg
    rw [← withDensity_mul q hw hwp,← withDensity_mul q hwq hwg]
    congr 1
    funext x
    change w x * wp x = wq x * wg x
    simp only [w,wp,wq,wg,← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (div_nonneg (Real.exp_nonneg _) hkq.le),hgsq]
    congr 1
    unfold z
    field_simp [hkp.ne',hkq.ne']
  refine ⟨g,hg,fun x => div_nonneg (hf0 x) (Real.sqrt_nonneg _),hgF2,hgD2,hmass,hpQ,?_⟩
  have hP₀ : ∀ᵐ x ∂P, f x ≠ 0 := by
    have hac : P ≪ p := tilted_absolutelyContinuous p ell
    apply hac.ae_le
    change ∀ᵐ x ∂(q.withDensity w), f x ≠ 0
    rw [ae_withDensity_iff hw]
    exact Eventually.of_forall fun x hx hfz => hx (by simp [w,hfz])
  filter_upwards [hP₀] with x hx
  have hxP : 0 < f x := (hf0 x).lt_of_ne hx.symm
  have hnp : ∀ᶠ y in 𝓝 x, 0 < f y :=
    hf.continuous.continuousAt.eventually (lt_mem_nhds hxP)
  have hlog : (fun y => Real.log (g y^2)) =ᶠ[𝓝 x]
      (fun y => Real.log (f y^2)-Real.log z) := by
    filter_upwards [hnp] with y hy
    rw [hgsq,Real.log_div (pow_ne_zero 2 hy.ne') hz.ne']
  rw [hlog.fderiv_eq,fderiv_sub_const]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Exact source Fisher prior energy on the actual numerator law. -/
def squareRootPriorFisher (q : Measure E) (f : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (fun z => Real.log (f z^2)) x‖^2)
    ∂(squareRootDensityLaw q f)

/-- An actual nonnegative C¹ square-root likelihood (including zeroes)
relative to a continuous log-concave Gibbs q obeys the exact v13 upper heat
dissipation in extended reals. No moment assumption on p or q is used. -/
theorem meanPosteriorKL_le_squareRootFisher [Nontrivial E]
    {W f : E → ℝ} {h v : ℝ} (hW : Continuous W)
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W) (hv : 0 < v)
    (hf : ContDiff ℝ 1 f) (hf0 : ∀ x, 0 ≤ f x)
    (hf2 : MemLp f 2 (gibbs W)) (hDf2 : MemLp (fderiv ℝ f) 2 (gibbs W))
    [IsProbabilityMeasure (squareRootDensityLaw (gibbs W) f)] :
    meanPosteriorKL (squareRootDensityLaw (gibbs W) f) (gibbs W) v ≤
      ENNReal.ofReal (v/(2*(1+h*v)))*squareRootPriorFisher (gibbs W) f := by
  let q := gibbs W
  let p := squareRootDensityLaw q f
  let : IsProbabilityMeasure q := gibbs_probability hIW
  let r := Real.sqrt v
  have hr := Real.sqrt_pos.mpr hv
  let A := fun x => ENNReal.ofReal (‖fderiv ℝ (fun z => Real.log (f z^2)) x‖^2)
  have hA : Measurable A :=
    ((measurable_fderiv ℝ (fun z : E => Real.log (f z^2))).norm.pow_const 2).ennreal_ofReal
  refine meanPosteriorKL_le_of_pointwise p q hv hA _ (fun y => ?_)
  let ell := fun x : E => -‖x-y‖^2/(2*r^2)
  let P := posterior p r y
  let Q := posterior q r y
  have hEll : Continuous ell := (((continuous_id.sub continuous_const).norm.pow 2).neg).div_const _
  have hL (x : E) : ell x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  obtain ⟨g,hg,hg0,hg2,hDg2,hgm,hP,hScore⟩ := common_tilt_squareRoot hf hf0 hf2 hDf2 hEll hL
  let V := posteriorPotential W v y
  let m := h+v⁻¹
  have hm : 0 < m := by dsimp [m]; positivity
  have hV : Continuous V :=
    hW.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  have hVs : StrongConvexOn univ m V := posteriorPotential_strongConvexOn W hsc v y
  have hQ : Q = gibbs V := posterior_eq_gibbs_potential W hIW hv y
  change MemLp g 2 Q at hg2
  change MemLp (fderiv ℝ g) 2 Q at hDg2
  change (∫ x, g x^2 ∂Q) = 1 at hgm
  rw [hQ] at hg2 hDg2 hgm
  have hbound := gibbs_kl_squareRootDensity_lowerOnly hm hV hVs hg hg0 hg2 hgm hDg2
  change klDiv P Q ≤ ENNReal.ofReal (v/(2*(1+h*v)))*(∫⁻ x, A x ∂P)
  change P = squareRootDensityLaw Q g at hP
  rw [hQ] at hP
  rw [← hP,← hQ] at hbound
  have ht : (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (fun z => Real.log (g z^2)) x‖^2) ∂P) =
      ∫⁻ x, A x ∂P :=
    lintegral_congr_ae (hScore.mono (fun x h => by
      change ENNReal.ofReal (‖fderiv ℝ (fun z => Real.log (g z^2)) x‖^2) =
        ENNReal.ofReal (‖fderiv ℝ (fun z => Real.log (f z^2)) x‖^2)
      rw [h]))
  have hcoef : 1/(2*m) = v/(2*(1+h*v)) := by
    dsimp [m] at *
    field_simp [hv.ne',hm.ne']
    ring
  simpa only [ht,hcoef] using hbound

/-- Finite initial KL and finite Fisher give the real upper bound without
any prior moment requirement. -/
theorem ct_heat_upper_squareRoot [Nontrivial E]
    {W f : E → ℝ} {h v : ℝ} (hW : Continuous W)
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W) (hv : 0 < v)
    (hf : ContDiff ℝ 1 f) (hf0 : ∀ x, 0 ≤ f x)
    (hf2 : MemLp f 2 (gibbs W)) (hDf2 : MemLp (fderiv ℝ f) 2 (gibbs W))
    [IsProbabilityMeasure (squareRootDensityLaw (gibbs W) f)]
    (hK : klDiv (squareRootDensityLaw (gibbs W) f) (gibbs W) ≠ ∞)
    (hF : squareRootPriorFisher (gibbs W) f ≠ ∞) :
    let p := squareRootDensityLaw (gibbs W) f
    (klDiv p (gibbs W)).toReal -
      (klDiv (heatLaw p v) (heatLaw (gibbs W) v)).toReal ≤
        (v/(2*(1+h*v)))*(squareRootPriorFisher (gibbs W) f).toReal := by
  let p := squareRootDensityLaw (gibbs W) f
  let : IsProbabilityMeasure (gibbs W) := gibbs_probability hIW
  have hbound := meanPosteriorKL_le_squareRootFisher hW hIW hh hsc hv hf hf0 hf2 hDf2
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF) hbound
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    (meanPosteriorKL_eq_drop p (gibbs W) hv hK).2] at hr
  exact hr

end
end ColdStartV13.HeatSquareRootUpper
