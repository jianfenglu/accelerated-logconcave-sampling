import ColdStartV13.WeakSquareRootFisher
import ColdStartV13.HeatPosteriorUpper
import ColdStartV13.HeatDeBruijnNoMoments

/-!
# Weak square-root likelihoods: exact upper Gaussian entropy drop

Use the true common-likelihood posteriors. The scalar square-root
normalization factor cancels the output density ratio, leaving the
reference posterior tower for the weak Dirichlet energy.
-/
namespace ColdStartV13.HeatWeakRootUpper

open MeasureTheory Filter Set InformationTheory ProbabilityTheory
open ColdStartV13.SobolevConvolutionL2 ColdStartV13.WeakSquareRootMollifier
open ColdStartV13.WeakSquareRootFisher ColdStartV13.GibbsSquareRootLogSobolev
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.HeatEquation (density normalizer prefactor gaussian_density_contDiff_pos)
open ColdStartV13.HeatTail ColdStartV13.HeatPosteriorUpper ColdStartV13.RelativeDeBruijn
open ColdStartV13.GaussianPosterior (posteriorKernel posteriorKernel_markov posteriorKernel_apply)
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def obsRatio (p q : Measure E) (v : ℝ) (y : E) : ℝ≥0∞ :=
  ENNReal.ofReal (density q v y / density p v y)

private theorem obsRatio_measurable (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] {v : ℝ} (hv : 0 < v) :
    Measurable (obsRatio p q v) :=
  ((gaussian_density_contDiff_pos q hv).1.continuous.measurable.div
    (gaussian_density_contDiff_pos p hv).1.continuous.measurable).ennreal_ofReal

private theorem heatLaw_withDensity_obsRatio (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] {v : ℝ} (hv : 0 < v) :
    (heatLaw p v).withDensity (obsRatio p q v) = heatLaw q v := by
  rw [heatLaw_eq_densityLaw p hv,heatLaw_eq_densityLaw q hv,densityLaw,densityLaw,
    ← withDensity_mul _ (gaussian_density_contDiff_pos p hv).1.continuous.measurable.ennreal_ofReal
      (obsRatio_measurable p q hv)]
  congr 1
  funext y
  have hp := (gaussian_density_contDiff_pos p hv).2 y
  change ENNReal.ofReal (density p v y) * ENNReal.ofReal (density q v y / density p v y) = _
  rw [← ENNReal.ofReal_mul hp.le]
  congr 1
  exact mul_div_cancel₀ _ hp.ne'

private theorem normalizer_pos_of_density (p : Measure E) [IsProbabilityMeasure p]
    {v : ℝ} (hv : 0 < v) (y : E) : 0 < normalizer p v y := by
  have hC : 0 < prefactor E v := by unfold prefactor; positivity
  have := (gaussian_density_contDiff_pos p hv).2 y
  exact (mul_pos_iff_of_pos_left hC).mp this

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem memLp_two_tilt {F : Type*} [NormedAddCommGroup F]
    {q : Measure E} {ell : E → ℝ} (hEll : Continuous ell) (hL : ∀ x, ell x ≤ 0)
    (hInt : Integrable (fun x => Real.exp (ell x)) q)
    {f : E → F} (hf : MemLp f 2 q) :
    MemLp f 2 (q.tilted ell) := by
  have hac : q.tilted ell ≪ q := tilted_absolutelyContinuous _ _
  refine (memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable.mono_ac hac)).2 ?_
  apply (integrable_tilted_iff hInt _).2
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  refine hi.mono' (hEll.rexp.aestronglyMeasurable.mul (hf.aestronglyMeasurable.norm.pow 2))
    (Eventually.of_forall fun x => ?_)
  change ‖Real.exp (ell x) * ‖f x‖^2‖ ≤ ‖f x‖^2
  rw [Real.norm_of_nonneg (by positivity)]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (hL x)) (sq_nonneg (‖f x‖))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem weakRootFisher_smul (q : Measure E) {D : E → E →L[ℝ] ℝ}
    (a : ℝ) (ha : 0 ≤ a) :
    weakRootFisher q (fun x => a • D x) =
      ENNReal.ofReal (a^2) * weakRootFisher q D := by
  unfold weakRootFisher energy
  simp_rw [norm_smul,Real.norm_of_nonneg ha,mul_pow,ENNReal.ofReal_mul (sq_nonneg a)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring

private theorem posterior_weakRoot_data
    (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {f : E → ℝ} (hf : Measurable f) {D : E → E →L[ℝ] ℝ}
    (hd : HasWeakFDeriv f D) (hf2 : MemLp f 2 q) (hD2 : MemLp D 2 q)
    (hp : p = squareRootDensityLaw q f) {v : ℝ} (hv : 0 < v) (y : E) :
    ∃ g : E → ℝ, ∃ G : E → E →L[ℝ] ℝ,
      HasWeakFDeriv g G ∧ MemLp g 2 (posterior q (Real.sqrt v) y) ∧
      MemLp G 2 (posterior q (Real.sqrt v) y) ∧
      (∫ x, g x^2 ∂(posterior q (Real.sqrt v) y)) = 1 ∧
      posterior p (Real.sqrt v) y = squareRootDensityLaw (posterior q (Real.sqrt v) y) g ∧
      weakRootFisher (posterior q (Real.sqrt v) y) G =
        obsRatio p q v y * weakRootFisher (posterior q (Real.sqrt v) y) D := by
  let ell : E → ℝ := fun x => -‖x-y‖^2/(2*v)
  let qp := normalizer q v y
  let pp := normalizer p v y
  have hq : 0 < qp := normalizer_pos_of_density q hv y
  have hp' : 0 < pp := normalizer_pos_of_density p hv y
  let a := Real.sqrt (qp/pp)
  let g : E → ℝ := fun x => a*f x
  let G : E → E →L[ℝ] ℝ := fun x => a • D x
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hEll : Continuous ell := (((continuous_id.sub continuous_const).norm.pow 2).neg).div_const _
  have hL (x : E) : ell x ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hI : Integrable (fun x => Real.exp (ell x)) q :=
    Integrable.of_bound hEll.rexp.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (hL x))
  have hqP : posterior q (Real.sqrt v) y = q.tilted ell := by
    unfold posterior
    rw [Real.sq_sqrt hv.le]
  have hpP : posterior p (Real.sqrt v) y = p.tilted ell := by
    unfold posterior
    rw [Real.sq_sqrt hv.le]
  have hgf : MemLp g 2 (q.tilted ell) := (memLp_two_tilt hEll hL hI hf2).const_mul a
  have hgD : MemLp G 2 (q.tilted ell) := (memLp_two_tilt hEll hL hI hD2).const_smul a
  have hgsq (x : E) : g x^2 = (qp/pp)*f x^2 := by
    change (a * f x)^2 = _
    rw [mul_pow,show a^2 = qp/pp from Real.sq_sqrt (div_nonneg hq.le hp'.le)]
  have hpp : pp = ∫ x, f x^2 * Real.exp (ell x) ∂q := by
    change (∫ x, Real.exp (ell x) ∂p) = _
    rw [hp, squareRootDensityLaw, integral_withDensity_eq_integral_toReal_smul₀
      (hf.pow_const 2).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  have hgm : ∫ x, g x^2 ∂(q.tilted ell) = 1 := by
    rw [integral_tilted]
    change (∫ x, (Real.exp (ell x)/qp) * g x^2 ∂q) = _
    simp_rw [hgsq]
    have hpt (x : E) : (Real.exp (ell x)/qp)*((qp/pp)*f x^2) =
        (f x^2 * Real.exp (ell x))/pp := by
      field_simp [hq.ne',hp'.ne']
    simp_rw [hpt]
    rw [integral_div,← hpp,div_self hp'.ne']
  have hgEq : p.tilted ell = squareRootDensityLaw (q.tilted ell) g := by
    let b := fun x => ENNReal.ofReal (f x^2)
    let bp := fun x => ENNReal.ofReal (Real.exp (ell x)/pp)
    let bq := fun x => ENNReal.ofReal (Real.exp (ell x)/qp)
    let bg := fun x => ENNReal.ofReal (g x^2)
    have hb : Measurable b := (hf.pow_const 2).ennreal_ofReal
    have hbp : Measurable bp := (hEll.rexp.measurable.div_const _).ennreal_ofReal
    have hbq : Measurable bq := (hEll.rexp.measurable.div_const _).ennreal_ofReal
    have hbg : Measurable bg := ((hf.const_mul a).pow_const 2).ennreal_ofReal
    change p.withDensity bp = (q.withDensity bq).withDensity bg
    rw [hp,squareRootDensityLaw,← withDensity_mul _ hb hbp,← withDensity_mul _ hbq hbg]
    congr 1
    funext x
    change ENNReal.ofReal (f x^2) * ENNReal.ofReal (Real.exp (ell x)/pp) =
      ENNReal.ofReal (Real.exp (ell x)/qp) * ENNReal.ofReal (g x^2)
    rw [← ENNReal.ofReal_mul (sq_nonneg (f x)),
      ← ENNReal.ofReal_mul (div_nonneg (Real.exp_nonneg _) hq.le),hgsq]
    congr 1
    field_simp [hq.ne',hp'.ne']
  have hRatio : ENNReal.ofReal (a^2) = obsRatio p q v y := by
    rw [obsRatio,density,density,Real.sq_sqrt (div_nonneg hq.le hp'.le)]
    have hC : 0 < prefactor E v := by unfold prefactor; positivity
    congr 1
    exact (mul_div_mul_left _ _ hC.ne').symm
  refine ⟨g,G,hd.const_smul a,by rwa [hqP],by rwa [hqP],by rwa [hqP],
    by simpa only [hqP,hpP] using hgEq,?_⟩
  rw [show G = fun x => a • D x by rfl,weakRootFisher_smul _ a ha,hRatio]

/-- Exact upper dissipation for normalized weak square-root likelihoods.
Both ambient probabilities are the actual laws, without moment assumptions. -/
theorem meanPosteriorKL_le_weakRootFisher [Nontrivial E]
    (p : Measure E) [IsProbabilityMeasure p]
    {W f : E → ℝ} {D : E → E →L[ℝ] ℝ} {h v : ℝ} (hv : 0 < v)
    (hW : Continuous W) (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W)
    (hf : Measurable f) (hDm : Measurable D) (hd : HasWeakFDeriv f D)
    (hf2 : MemLp f 2 (gibbs W)) (hD2 : MemLp D 2 (gibbs W))
    (hp : p = squareRootDensityLaw (gibbs W) f) :
    meanPosteriorKL p (gibbs W) v ≤
      ENNReal.ofReal (v/(2*(1+h*v)))*weakRootFisher (gibbs W) D := by
  let q := gibbs W
  let : IsProbabilityMeasure q := gibbs_probability hIW
  let r := Real.sqrt v
  let c := ENNReal.ofReal (v/(2*(1+h*v)))
  let F := fun x => ENNReal.ofReal (‖D x‖^2)
  have hF : Measurable F := (hDm.norm.pow_const 2).ennreal_ofReal
  let : IsMarkovKernel (posteriorKernel q r) := posteriorKernel_markov q (Real.sqrt_pos.mpr hv)
  let J := fun y => weakRootFisher (posterior q r y) D
  have hJ : Measurable J := by
    dsimp [J,weakRootFisher,energy,F]
    simp_rw [← posteriorKernel_apply q r]
    exact measurable_const.mul hF.lintegral_kernel
  have hcoef : 1/(2*(h+v⁻¹)) = v/(2*(1+h*v)) := by
    field_simp [hv.ne',show h+v⁻¹ ≠ 0 by positivity,show 1+h*v ≠ 0 by positivity]
    ring
  have hpt (y : E) : klDiv (posterior p r y) (posterior q r y) ≤
      c*(obsRatio p q v y * J y) := by
    obtain ⟨g,G,hg,hg2,hG2,hgm,hpG,hE⟩ :=
      posterior_weakRoot_data p q hf hd hf2 hD2 hp hv y
    let U := posteriorPotential W v y
    have hU : Continuous U :=
      hW.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
    have hQ : posterior q r y = gibbs U := posterior_eq_gibbs_potential W hIW hv y
    change MemLp g 2 (posterior q r y) at hg2
    change MemLp G 2 (posterior q r y) at hG2
    change (∫ x, g x^2 ∂(posterior q r y)) = 1 at hgm
    rw [hQ] at hg2 hG2 hgm
    have hL := (gibbs_kl_weak_squareRootDensity (by positivity : 0 < h+v⁻¹)
      hU (posteriorPotential_strongConvexOn W hsc v y) hg hg2 hG2 hgm).2.2
    rw [← hQ,← hpG,hE,hcoef] at hL
    exact hL
  calc
    _ ≤ ∫⁻ y, c*(obsRatio p q v y*J y) ∂(heatLaw p v) := lintegral_mono hpt
    _ = c*(∫⁻ y, J y ∂(heatLaw q v)) := by
      have hm : Measurable (fun y => obsRatio p q v y * J y) :=
        (obsRatio_measurable p q hv).mul hJ
      rw [lintegral_const_mul c hm]
      have hE := lintegral_withDensity_eq_lintegral_mul (heatLaw p v)
        (obsRatio_measurable p q hv) hJ
      rw [heatLaw_withDensity_obsRatio p q hv] at hE
      exact congrArg (fun z => c*z) hE.symm
    _ = _ := by
      change c*(∫⁻ y, (4:ℝ≥0∞)*(∫⁻ x, F x ∂posterior q r y) ∂(heatLaw q v)) = _
      have hm : Measurable (fun y => ∫⁻ x, F x ∂posterior q r y) := by
        simp_rw [← posteriorKernel_apply q r]
        exact hF.lintegral_kernel
      rw [lintegral_const_mul _ hm,posterior_lintegral_tower q hv hF]
      rfl

/-- Intrinsic extended Fisher energy of an actual relative law. It is
infinite if its canonical square root has no square-integrable
distributional derivative. The derivative is unique in the positive
Gibbs weight class. -/
def canonicalWeakFisher (p q : Measure E) : ℝ≥0∞ := by
  classical
  exact if h : ∃ D : E → E →L[ℝ] ℝ, HasWeakFDeriv (canonicalRoot p q) D ∧ MemLp D 2 q
  then weakRootFisher q h.choose
  else ⊤

theorem canonicalWeakFisher_eq {p q : Measure E} (hq : q ≪ (volume : Measure E))
    {D : E → E →L[ℝ] ℝ} (hD : HasWeakFDeriv (canonicalRoot p q) D)
    (hD2 : MemLp D 2 q) : canonicalWeakFisher p q = weakRootFisher q D := by
  classical
  have h : ∃ G : E → E →L[ℝ] ℝ, HasWeakFDeriv (canonicalRoot p q) G ∧ MemLp G 2 q :=
    ⟨D,hD,hD2⟩
  rw [canonicalWeakFisher,dite_eq_left h]
  have he : h.choose =ᵐ[q] D := hq.ae_le (h.choose_spec.1.unique hD)
  unfold weakRootFisher energy
  rw [lintegral_congr_ae (he.mono fun x hx => congrArg (fun t => ENNReal.ofReal (‖t‖^2)) hx)]

theorem meanPosteriorKL_le_canonicalRoot [Nontrivial E]
    (p : Measure E) [IsProbabilityMeasure p]
    {W : E → ℝ} {D : E → E →L[ℝ] ℝ} {h v : ℝ} (hv : 0 < v)
    (hW : Continuous W) (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W) (hpq : p ≪ gibbs W)
    (hD : HasWeakFDeriv (canonicalRoot p (gibbs W)) D) (hD2 : MemLp D 2 (gibbs W)) :
    meanPosteriorKL p (gibbs W) v ≤
      ENNReal.ofReal (v/(2*(1+h*v)))*weakRootFisher (gibbs W) D := by
  let q := gibbs W
  let : IsProbabilityMeasure q := gibbs_probability hIW
  obtain ⟨hf2,_,hp⟩ := canonicalRoot_probability hpq
  have hfa : Measurable (canonicalRoot p q) :=
    Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv p q).ennreal_toReal
  let G := hD2.aestronglyMeasurable.mk D
  have hG : Measurable G := hD2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hDG : D =ᵐ[q] G := hD2.aestronglyMeasurable.ae_eq_mk
  have hG2 : MemLp G 2 q := (memLp_congr_ae hDG).1 hD2
  have hGweak := hD.congr EventuallyEq.rfl ((absolutelyContinuous_tilted hIW).ae_le hDG)
  have hbound := meanPosteriorKL_le_weakRootFisher p hv hW hIW hh hsc hfa hG hGweak hf2 hG2 hp.symm
  have hEq : weakRootFisher q G = weakRootFisher q D := by
    unfold weakRootFisher energy
    rw [lintegral_congr_ae (hDG.symm.mono (fun x hx => congrArg (fun t => ENNReal.ofReal (‖t‖^2)) hx))]
  exact hbound.trans_eq (congrArg (fun z => ENNReal.ofReal (v/(2*(1+h*v)))*z) hEq)

/-- Exact manuscript upper inequality, as an extended bound when the
intrinsic time-zero Fisher energy may be infinite. -/
theorem ct_heat_upper_canonicalWeakFisher [Nontrivial E]
    (p : Measure E) [IsProbabilityMeasure p]
    {W : E → ℝ} {h v : ℝ} (hv : 0 < v) (hW : Continuous W)
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W)
    (hK : klDiv p (gibbs W) ≠ ⊤) :
    ENNReal.ofReal ((klDiv p (gibbs W)).toReal -
      (klDiv (heatLaw p v) (heatLaw (gibbs W) v)).toReal) ≤
      ENNReal.ofReal (v/(2*(1+h*v)))*canonicalWeakFisher p (gibbs W) := by
  classical
  let q := gibbs W
  let : IsProbabilityMeasure q := gibbs_probability hIW
  have hpq : p ≪ q := (klDiv_ne_top_iff.mp hK).1
  have hmean := meanPosteriorKL_eq_drop p q hv hK
  rw [← hmean.2,ENNReal.ofReal_toReal hmean.1]
  by_cases h : ∃ D : E → E →L[ℝ] ℝ, HasWeakFDeriv (canonicalRoot p q) D ∧ MemLp D 2 q
  · rw [canonicalWeakFisher,dite_eq_left h]
    exact meanPosteriorKL_le_canonicalRoot p hv hW hIW hh hsc hpq h.choose_spec.1 h.choose_spec.2
  · rw [canonicalWeakFisher,dite_eq_right h,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))]
    exact le_top

/-- The three assertions in v13 (ct-heat), for the actual Gaussian laws.
The time-zero Fisher information is the canonical weak square-root
energy, with +∞ meaning absence of square-integrable weak derivative. -/
theorem ct_heat_v13 [Nontrivial E]
    (p : Measure E) [IsProbabilityMeasure p]
    {W : E → ℝ} {h v : ℝ} (hv : 0 < v) (hW : Continuous W)
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W)
    (hK : klDiv p (gibbs W) ≠ ⊤) :
    let q := gibbs W
    let K := fun u => (klDiv (heatLaw p u) (heatLaw q u)).toReal
    let Δ := (klDiv p q).toReal - K v
    HasDerivAt K (-(HeatEndpoint.relativeFisher p q v)/2) v ∧
      (1+h*v)*v/2 * HeatEndpoint.relativeFisher p q v ≤ Δ ∧
      ENNReal.ofReal Δ ≤ ENNReal.ofReal (v/(2*(1+h*v)))*canonicalWeakFisher p q := by
  let q := gibbs W
  let : IsProbabilityMeasure q := gibbs_probability hIW
  have hL := (HeatPosteriorLowerOnly.ct_heat_lowerOnly p hW hIW hh hsc hv hK).2
  rw [HeatPositiveCurvatureDeBruijn.observedFisher_eq_heatFisher p q hv] at hL
  exact ⟨HeatDeBruijnNoMoments.relative_deBruijn_noMoments p hW hIW hh hsc hv hK,
    hL,ct_heat_upper_canonicalWeakFisher p hv hW hIW hh hsc hK⟩

end
end ColdStartV13.HeatWeakRootUpper
