import ColdStartV13.JointPoincare
import ColdStartV13.BLPairEnergy
import Mathlib.RingTheory.PowerSeries.Log

/-!
# The tested score slot of the normalized Appell moments

The linear coefficient is the actual centered observable. Testing
it against the exact higher-degree contraction costs its own
standard deviation, rather than the norm of an arbitrary slot.
-/

namespace ColdStartV13.AppellTestedSlot

open MeasureTheory ProbabilityTheory Set Finset InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.AppellEnergy ColdStartV13.AppellCoefficients
open ColdStartV13.JointPoincare ColdStartV13.GaussianConvolution
open scoped ENNReal

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem singleAntidiagonal (i : ι) :
    antidiagonal (Finsupp.single i (1:ℕ)) = {(0,Finsupp.single i 1),(Finsupp.single i 1,0)} := by
  have hn : antidiagonal (1:ℕ) = {(0,1),(1,0)} := by decide
  rw [Finsupp.antidiagonal_single,hn]
  simp

omit [DecidableEq ι] in
private theorem factorial_single (i : ι) : multiFactorial (Finsupp.single i (1:ℕ)) = 1 := by
  classical
  unfold multiFactorial
  apply prod_eq_one
  intro j _
  by_cases h : j=i
  · subst j; simp
  · simp [Finsupp.single_eq_of_ne h]

omit [DecidableEq ι] in
private theorem exp_coeff_one (i : ι) :
    MvPowerSeries.coeff (Finsupp.single i 1) (expSeries : MvPowerSeries ι (P ι)) =
      MvPolynomial.X i := by
  change MvPolynomial.monomial (Finsupp.single i 1) (multiFactorial _ )⁻¹ = _
  rw [factorial_single,inv_one,MvPolynomial.X]

omit [DecidableEq ι] in
private theorem exp_coeff_zero :
    MvPowerSeries.coeff 0 (expSeries : MvPowerSeries ι (P ι)) = 1 := by
  change MvPolynomial.monomial 0 (multiFactorial (0 : E ι))⁻¹ = _
  simp [multiFactorial, MvPolynomial.monomial_zero']

omit [DecidableEq ι] in
private theorem mgf_constantCoeff (q : Measure (V ι)) [IsProbabilityMeasure q] :
    MvPowerSeries.constantCoeff (momentSeries q) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change (∫ z, eval (MvPowerSeries.coeff 0 expSeries) z ∂q) = 1
  rw [exp_coeff_zero]
  simp [eval]

/-- The first coordinate coefficient of the genuine normalized
exponential is that coordinate centered by its actual mean. -/
theorem appell_coord (q : Measure (V ι)) [IsProbabilityMeasure q] (i : ι) (z : V ι) :
    appell q (Finsupp.single i 1) z = z i-∫ x, x i ∂q := by
  have h0 : MvPowerSeries.coeff 0 (momentSeries q)⁻¹ = 1 := by
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_inv,
      mgf_constantCoeff,inv_one]
  have hs : (Finsupp.single i (1:ℕ)) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have h1 : MvPowerSeries.coeff (Finsupp.single i 1) (momentSeries q)⁻¹ =
      -(∫ x, x i ∂q) := by
    rw [MvPowerSeries.coeff_inv,ite_eq_right hs,mgf_constantCoeff,inv_one,singleAntidiagonal]
    have h01 : (0 : E ι) < Finsupp.single i 1 := lt_of_le_of_ne bot_le hs.symm
    simp only [sum_insert (show (0,Finsupp.single i (1:ℕ)) ∉
        {(Finsupp.single i 1,0)} by simp [hs]),
      lt_irrefl,ite_false,sum_singleton,ite_eq_left h01,h0,mul_one,zero_add,neg_mul,one_mul]
    change -(∫ z, eval (MvPowerSeries.coeff (Finsupp.single i 1) expSeries) z ∂q) = _
    rw [exp_coeff_one]
    simp [eval]
  unfold appell normalizedSeries
  rw [MvPowerSeries.coeff_mul,singleAntidiagonal]
  simp only [sum_insert (show (0,Finsupp.single i (1:ℕ)) ∉
      {(Finsupp.single i 1,0)} by simp [hs]),sum_singleton,
    MvPowerSeries.coeff_map,h0,h1,exp_coeff_zero,exp_coeff_one]
  simp [eval,sub_eq_add_neg,add_comm]

omit [DecidableEq ι] in
def linearProj (v z : V ι) : ℝ := ∑ i, v i*z i

omit [DecidableEq ι] in
private def linearPoly (v : V ι) : P ι := ∑ i, MvPolynomial.C (v i)*MvPolynomial.X i

omit [DecidableEq ι] in
private theorem linearProj_eq (v : V ι) : linearProj v = eval (linearPoly v) := by
  funext z
  simp [linearProj,linearPoly,eval]

omit [Fintype ι] [DecidableEq ι] in
private def oneWordEquiv : (Fin 1 → ι) ≃ ι where
  toFun ix := ix 0
  invFun i _ := i
  left_inv ix := funext fun i => congrArg ix (Subsingleton.elim 0 i)
  right_inv _ := rfl

/-- The entire first-degree contraction is the centered linear test,
including the exact degree-one normalization of the tensor. -/
theorem contract_one_eq_centered (q : Measure (V ι)) [IsProbabilityMeasure q]
    (hq : PolynomialMoments q) (v z : V ι) :
    contract q 1 (fun ix => v (ix 0)) z = linearProj v z-∫ x, linearProj v x ∂q := by
  unfold contract contractPoly
  have hword (ix : Fin 1 → ι) : wordIndex 1 ix = Finsupp.single (ix 0) 1 := by
    simp [wordIndex]
  have hz :
      eval (∑ ix : Fin 1 → ι, (v (ix 0)*multiFactorial (wordIndex 1 ix)/((1 : ℕ).factorial : ℝ)) •
        MvPowerSeries.coeff (wordIndex 1 ix) (normalizedSeries q)) z =
          ∑ ix : Fin 1 → ι, v (ix 0)*appell q (Finsupp.single (ix 0) 1) z := by
    simp [hword,factorial_single,eval,appell,MvPolynomial.smul_eq_C_mul]
  rw [hz]
  have he : (∑ ix : Fin 1 → ι, v (ix 0)*appell q (Finsupp.single (ix 0) 1) z) =
      ∑ i : ι, v i*appell q (Finsupp.single i 1) z :=
    Fintype.sum_equiv oneWordEquiv _ _ (fun _ => rfl)
  rw [he]
  simp only [appell_coord,mul_sub,sum_sub_distrib,linearProj]
  congr 1
  simp_rw [← integral_const_mul]
  rw [integral_finsetSum Finset.univ]
  intro i _
  have h : Integrable (fun x : V ι => x i) q := by
    have he : eval (MvPolynomial.X i : P ι) = fun x : V ι => x i := by funext x; simp [eval]
    simpa only [he] using hq (MvPolynomial.X i)
  exact h.const_mul _

omit [DecidableEq ι] in
private theorem polynomial_memLp {q : Measure (V ι)} (hq : PolynomialMoments q) (p : P ι) :
    MemLp (eval p) 2 q := by
  apply (memLp_two_iff_integrable_sq ((hq p).aestronglyMeasurable)).mpr
  have h : (fun z => (eval p z)^2) = eval (p^2) := by funext z; simp [eval]
  rw [h]
  exact hq _

omit [DecidableEq ι] in
private theorem cauchy_integral (q : Measure (V ι)) {f g : V ι → ℝ}
    (hf : MemLp f 2 q) (hg : MemLp g 2 q) :
    |∫ z, f z*g z ∂q| ≤
      Real.sqrt (∫ z, (f z)^2 ∂q) * Real.sqrt (∫ z, (g z)^2 ∂q) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have ht : ENNReal.ofReal 2 = 2 := by norm_num
  have hf' : MemLp f (ENNReal.ofReal 2) q := by simpa only [ht] using hf
  have hg' : MemLp g (ENNReal.ofReal 2) q := by simpa only [ht] using hg
  have h := integral_mul_norm_le_Lp_mul_Lq hpq hf' hg'
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] at h
  refine le_trans ?_ h
  simpa only [Real.norm_eq_abs, abs_mul] using
    (norm_integral_le_integral_norm (μ := q) (f := fun z => f z*g z))

/-- A first-slot test costs its own standard deviation, not its
coefficient norm. The remaining arbitrary group of slots is still
bounded in the full Hilbert–Schmidt norm. -/
theorem tested_linear_moment (q : Measure (V ι)) [IsProbabilityMeasure q]
    (hq : PolynomialMoments q) (hp : CoordinatePoincare q 1) (n : ℕ)
    (v : V ι) (T : (Fin n → ι) → ℝ) :
    |∫ z, contract q 1 (fun ix => v (ix 0)) z*contract q n T z ∂q| ≤
      Real.sqrt (variance (linearProj v) q)*Real.sqrt (∑ ix, (T ix)^2) := by
  have he : (∫ z, (contract q 1 (fun ix => v (ix 0)) z)^2 ∂q) =
      variance (linearProj v) q := by
    have hme : AEMeasurable (linearProj v) q := by
      rw [linearProj_eq]
      exact (hq _).aemeasurable
    rw [variance_eq_integral hme]
    simp_rw [contract_one_eq_centered q hq]
  have h1 : MemLp (contract q 1 (fun ix => v (ix 0))) 2 q :=
    polynomial_memLp hq _
  have h2 : MemLp (contract q n T) 2 q := polynomial_memLp hq _
  have hE := contract_energy_le q hq zero_le_one hp n T
  simp only [one_pow,one_mul] at hE
  have h := cauchy_integral q h1 h2
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (Real.sqrt_nonneg _))

/-- Embed a test vector only in the force half of the standardized joint
position / score graph. -/
def scoreTest (v : V ι) : V (Sum ι ι) :=
  WithLp.toLp 2 (Sum.elim (fun _ => 0) (fun i => v i))

private theorem scoreTest_eq (F : V ι → ℝ) (a r : ℝ) (v z : V ι) :
    linearProj (scoreTest v) (jointMap F a r z) =
      (a*(Real.sqrt 2*r))⁻¹ * fderiv ℝ F z v := by
  unfold linearProj
  rw [Fintype.sum_sum_type]
  simp only [scoreTest,PiLp.toLp_apply,Sum.elim_inl,Sum.elim_inr,zero_mul,
    sum_const_zero,zero_add,jointMap_score,← mul_div_assoc,← sum_div]
  rw [← inner_gradient_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
  simp only [div_eq_mul_inv,mul_comm]

private theorem score_variance_graph (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z => Real.exp (-F z)) volume) {r : ℝ} (hr : 0 < r)
    (y v : V ι) :
    variance (linearProj (scoreTest v)) (jointLaw (GibbsCurvature.gibbs F) r y F a) =
      ((a:ℝ)*(Real.sqrt 2*r))⁻¹^2 * V13PosteriorForce.forceVariance F r y v := by
  let q := posterior (GibbsCurvature.gibbs F) r y
  have hm : AEMeasurable (jointMap F a r) q :=
    (jointMap_lipschitz F ha hr hL).continuous.measurable.aemeasurable
  let : IsProbabilityMeasure (GibbsCurvature.gibbs F) := GibbsCurvature.gibbs_probability hZ
  have hI := jointLaw_polynomialMoments (GibbsCurvature.gibbs F) hr y F a hF hL
  have hl : AEMeasurable (linearProj (scoreTest v)) (q.map (jointMap F a r)) := by
    rw [linearProj_eq]
    exact (hI _).aemeasurable
  change variance (linearProj (scoreTest v)) (q.map (jointMap F a r)) = _
  rw [variance_map hl hm]
  have he : linearProj (scoreTest v) ∘ jointMap F a r =
      fun z => ((a:ℝ)*(Real.sqrt 2*r))⁻¹ * fderiv ℝ F z v := by
    funext z
    exact scoreTest_eq F a r v z
  have hX : AEMeasurable (fun z => fderiv ℝ F z v) q :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      (hF.continuous_fderiv one_ne_zero)).measurable.aemeasurable
  rw [he,variance_const_mul,V13PosteriorForce.forceVariance,covariance_self hX]

/-- Actual tested-score refinement in Appendix A: once the exact
force covariance-to-Hessian inequality is inserted, the tested
slot costs √(H[v,v]/(2a)); the other slots retain unit HS norm. -/
theorem tested_score_moment (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z => Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0 < r) (y v : V ι)
    (hH : V13PosteriorForce.forceVariance F r y v ≤
      ((a:ℝ)*r^2)*V13PosteriorForce.observationHessian F r y v)
    (n : ℕ) (T : (Fin n → Sum ι ι) → ℝ) :
    let q := jointLaw (GibbsCurvature.gibbs F) r y F a
    |∫ z, contract q 1 (fun ix => scoreTest v (ix 0)) z*contract q n T z ∂q| ≤
      Real.sqrt (V13PosteriorForce.observationHessian F r y v/(2*(a:ℝ))) *
        Real.sqrt (∑ ix, (T ix)^2) := by
  intro q
  let : IsProbabilityMeasure (GibbsCurvature.gibbs F) := GibbsCurvature.gibbs_probability hZ
  let : IsProbabilityMeasure q := jointLaw_isProbability (GibbsCurvature.gibbs F) r y F a hF hL
  have hq := jointLaw_polynomialMoments (GibbsCurvature.gibbs F) hr y F a hF hL
  have hP := jointLaw_poincare_unit F ha hF hcv hL hZ hr y
  refine (tested_linear_moment q hq hP n (scoreTest v) T).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  rw [show q = jointLaw (GibbsCurvature.gibbs F) r y F a from rfl,
    score_variance_graph F ha hF hL hZ hr y v]
  calc
    _ ≤ ((a:ℝ)*(Real.sqrt 2*r))⁻¹^2 *
      (((a:ℝ)*r^2)*V13PosteriorForce.observationHessian F r y v) :=
      mul_le_mul_of_nonneg_left hH (sq_nonneg _)
    _ = _ := by
      have ha' : (0:ℝ) < a := ha
      rw [inv_pow]
      simp only [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      field_simp [ha'.ne',hr.ne']

open ColdStartV13.GibbsCurvature

omit [DecidableEq ι] in
private theorem prior_scaled_fderiv (U : V ι → ℝ) (hU : Differentiable ℝ U) (a : ℝ)
    (x : V ι) :
    fderiv ℝ (scaledPotential U a) x = Real.sqrt a • fderiv ℝ U (Real.sqrt a • x) := by
  have h := (hU (Real.sqrt a • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul (Real.sqrt a))
  convert h.fderiv using 1
  · rfl
  · ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]

omit [DecidableEq ι] in
private theorem prior_scaled_lipschitz {U : V ι → ℝ} (hd : Differentiable ℝ U)
    (a : NNReal) (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖) :
    LipschitzWith a (fderiv ℝ (scaledPotential U a)) := by
  let s := Real.sqrt (a:ℝ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s^2 = (a:ℝ) := Real.sq_sqrt a.coe_nonneg
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, prior_scaled_fderiv U hd a x, prior_scaled_fderiv U hd a y,
    ← smul_sub, norm_smul, dist_eq_norm]
  have hh := hLip (s • x) (s • y)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs] at hh
  rw [Real.norm_of_nonneg hs]
  refine (mul_le_mul_of_nonneg_left hh hs).trans_eq ?_
  rw [← hs₂]
  ring

/-- Tested score-slot bound for the actual scaled v13 prior. The
anisotropic variance inequality is discharged by the checked
Brascamp–Lieb pair energy theorem, not an additional hypothesis. -/
theorem v13_tested_score_moment {U : V ι → ℝ} {κ : ℝ} {a : NNReal} {r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (y v : V ι)
    (n : ℕ) (T : (Fin n → Sum ι ι) → ℝ) :
    let F := scaledPotential U a
    let q := jointLaw (gibbs F) r y F a
    |∫ z, contract q 1 (fun ix => scoreTest v (ix 0)) z*contract q n T z ∂q| ≤
      Real.sqrt (V13PosteriorForce.observationHessian F r y v/(2*(a:ℝ))) *
        Real.sqrt (∑ ix, (T ix)^2) := by
  intro F q
  have ha' : (0:ℝ) < a := ha
  have hm : 0 < κ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hk)
  have hL := prior_scaled_lipschitz hd a hLip
  let S : V ι →L[ℝ] V ι := Real.sqrt (a:ℝ) • ContinuousLinearMap.id ℝ (V ι)
  have hDF : Differentiable ℝ F := hd.comp S.differentiable
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.mpr ⟨hDF,hL.continuous⟩
  have hcvU : ConvexOn ℝ univ U := strongConvexOn_zero.mp (hsc.mono hm.le)
  have hcv : ConvexOn ℝ univ F := by
    refine ⟨convex_univ, ?_⟩
    intro x _ z _ s t hs ht hst
    let c := Real.sqrt (a:ℝ)
    have h := hcvU.2 (Set.mem_univ (c • x)) (Set.mem_univ (c • z)) hs ht hst
    change U (c • (s • x+t • z)) ≤ s*U (c • x)+t*U (c • z)
    rw [smul_add,smul_comm c s,smul_comm c t]
    exact h
  have hZU := gibbs_integrable_of_mode hm hsc hd.continuous x₀ hmode
  have hZ : Integrable (fun z => Real.exp (-F z)) volume := scaled_integrable (U := U) ha' hZU
  exact tested_score_moment F ha hF hcv hL hZ hr y v
    (BLPairEnergy.v13_force_bound hk ha' hr hsc hd hLip x₀ hmode y v) n T

/-- The formal logarithm of a series with unit constant coefficient
leaves its linear coefficient exactly unchanged; the coefficient ring
may itself be the full multivariate power-series ring of the right block. -/
theorem logOf_one_coeff {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : PowerSeries R) (hA : PowerSeries.constantCoeff A = 1) :
    PowerSeries.coeff 1 (PowerSeries.logOf A) = PowerSeries.coeff 1 A := by
  have h0 : PowerSeries.constantCoeff (A-1) = 0 := by simp [hA]
  rw [PowerSeries.logOf, PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' h0)]
  rw [finsum_eq_single _ 1]
  · simp [PowerSeries.coeff_one]
  · intro n hn
    rcases Nat.eq_zero_or_pos n with h | h
    · subst n
      simp
    · rw [PowerSeries.coeff_one_pow, h0, zero_pow (by omega : n-1≠0), mul_zero, smul_zero]

omit [DecidableEq ι] in
private theorem contract_zero_one (q : Measure (V ι)) [IsProbabilityMeasure q]
    (z : V ι) : contract q 0 (fun _ => 1) z = 1 := by
  classical
  let ix : Fin 0 → ι := Fin.elim0
  unfold contract contractPoly
  rw [Finset.sum_eq_single ix
    (fun j _ hj => (hj (Subsingleton.elim _ _)).elim)
    (fun hj => (hj (mem_univ _)).elim)]
  have hh : multiFactorial (0 : E ι)=1 := by simp [multiFactorial]
  simpa only [wordIndex,hh,one_mul,Nat.factorial_zero,Nat.cast_one,div_one,one_smul,appell]
    using appell_zero q z

/-- The two-block mixed moment series, after restricting the left
formal variable to the scalar line in direction v. The right block
keeps all its multivariate coefficients. -/
def lineMixedMomentRow (q : Measure (V ι)) (v : V ι) (k : ℕ) :
    MvPowerSeries ι ℝ :=
  fun α => ∫ z, contract q k (fun ix => ∏ j, v (ix j)) z * appell q α z ∂q

def lineMixedMomentSeries (q : Measure (V ι)) (v : V ι) :
    PowerSeries (MvPowerSeries ι ℝ) :=
  PowerSeries.mk (lineMixedMomentRow q v)

omit [DecidableEq ι] in
private theorem coeff_lineMixedMomentSeries (q : Measure (V ι)) (v : V ι)
    (k : ℕ) (α : E ι) :
    MvPowerSeries.coeff α (PowerSeries.coeff k (lineMixedMomentSeries q v)) =
      ∫ z, contract q k (fun ix => ∏ j, v (ix j)) z * appell q α z ∂q := by
  rw [lineMixedMomentSeries,PowerSeries.coeff_mk]
  rfl

theorem lineMixedMomentSeries_const (q : Measure (V ι)) [IsProbabilityMeasure q]
    (hq : PolynomialMoments q) (v : V ι) :
    PowerSeries.constantCoeff (lineMixedMomentSeries q v) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  ext α
  rw [coeff_lineMixedMomentSeries]
  have hT : (fun ix : Fin 0 → ι => ∏ j : Fin 0, v (ix j)) = fun _ => 1 := by funext ix; simp
  change (∫ z, contract q 0 (fun ix => ∏ j, v (ix j)) z * appell q α z ∂q) =
    MvPowerSeries.coeff α 1
  simp_rw [hT,contract_zero_one q,one_mul]
  rw [integral_appell q hq, MvPowerSeries.coeff_one]

/-- Right-block contraction of the coefficient linear in the
left formal variable in the logarithm of the actual mixed series. -/
def testedLogCoeff (q : Measure (V ι)) (v : V ι) (n : ℕ) (T : (Fin n → ι) → ℝ) : ℝ :=
  ∑ ix, (T ix*multiFactorial (wordIndex n ix)/(n.factorial : ℝ)) *
    MvPowerSeries.coeff (wordIndex n ix) (PowerSeries.coeff 1 (PowerSeries.logOf (lineMixedMomentSeries q v)))

theorem testedLogCoeff_eq_moment (q : Measure (V ι)) [IsProbabilityMeasure q]
    (hq : PolynomialMoments q) (v : V ι) (n : ℕ) (T : (Fin n → ι) → ℝ) :
    testedLogCoeff q v n T = ∫ z, contract q 1 (fun ix => v (ix 0)) z*contract q n T z ∂q := by
  unfold testedLogCoeff
  rw [logOf_one_coeff (lineMixedMomentSeries q v) (lineMixedMomentSeries_const q hq v)]
  simp_rw [coeff_lineMixedMomentSeries]
  have hT : (fun ix : Fin 1 → ι => ∏ j : Fin 1, v (ix j)) = fun ix => v (ix 0) := by
    funext ix
    rw [Fin.prod_univ_succ]
    simp
  let f := contract q 1 (fun ix => v (ix 0))
  let w (j : Fin n → ι) := T j*multiFactorial (wordIndex n j)/(n.factorial : ℝ)
  have hR (z : V ι) : contract q n T z = ∑ j, w j*appell q (wordIndex n j) z := by
    simp only [contract,contractPoly,appell,w,eval,map_sum,MvPolynomial.smul_eq_C_mul,
      map_mul,MvPolynomial.eval_C]
  change (∑ ix, w ix*(∫ z, contract q 1 (fun i => ∏ j, v (i j)) z*
        appell q (wordIndex n ix) z ∂q)) =
    ∫ z, f z*contract q n T z ∂q
  simp_rw [hT,hR,mul_sum]
  rw [integral_finsetSum Finset.univ]
  · apply sum_congr rfl
    intro j _
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by dsimp only [f]; ring
  · intro j _
    let p := contractPoly q 1 (fun ix => v (ix 0))
    let A := MvPowerSeries.coeff (wordIndex n j) (normalizedSeries q)
    have hint : Integrable (eval (p*(MvPolynomial.C (w j)*A))) q := hq _
    have he : (fun z => f z*(w j*appell q (wordIndex n j) z)) =
        eval (p*(MvPolynomial.C (w j)*A)) := by
      funext z
      simp [p,A,eval,contract,appell,f]
    rw [he]
    exact hint

/-- Exact tested logarithmic coefficient refinement for the true
scaled v13 posterior, normalized as in Appendix A. -/
theorem v13_tested_log_coeff {U : V ι → ℝ} {κ : ℝ} {a : NNReal} {r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (y v : V ι)
    (n : ℕ) (T : (Fin n → Sum ι ι) → ℝ) :
    let F := scaledPotential U a
    let q := jointLaw (gibbs F) r y F a
    |testedLogCoeff q (scoreTest v) n T| ≤
      Real.sqrt (V13PosteriorForce.observationHessian F r y v/(2*(a:ℝ))) *
        Real.sqrt (∑ ix, (T ix)^2) := by
  intro F q
  have hm : 0 < κ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hk)
  have hL := prior_scaled_lipschitz hd a hLip
  let S : V ι →L[ℝ] V ι := Real.sqrt (a:ℝ) • ContinuousLinearMap.id ℝ (V ι)
  have hDF : Differentiable ℝ F := hd.comp S.differentiable
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.mpr ⟨hDF,hL.continuous⟩
  have hZ : Integrable (fun z => Real.exp (-F z)) volume :=
    scaled_integrable (U := U) (show (0:ℝ) < a from ha)
      (gibbs_integrable_of_mode hm hsc hd.continuous x₀ hmode)
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  let : IsProbabilityMeasure q := jointLaw_isProbability (gibbs F) r y F a hF hL
  have hq : PolynomialMoments q := jointLaw_polynomialMoments (gibbs F) hr y F a hF hL
  rw [testedLogCoeff_eq_moment q hq]
  exact v13_tested_score_moment hk ha hr hsc hd hLip x₀ hmode y v n T

end

end ColdStartV13.AppellTestedSlot
