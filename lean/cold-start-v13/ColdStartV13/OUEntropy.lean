import ColdStartV13.HeatShortTimeDrops
import ColdStartV13.ExactLMCMixing
import ColdStartV13.GaussianObservationTwo
import ColdStartV13.OUMarkov

/-!
# Entropy contraction of actual Ornstein–Uhlenbeck observations

The heat lower dissipation bound plus the smoothed-reference Gibbs LSI
give the quantitative entropy decrease. A genuine Gaussian rotation
shows stationarity; the affine OU law is a scaled heat law.
-/
namespace ColdStartV13.OUEntropy

open MeasureTheory ProbabilityTheory InformationTheory Filter Set InnerProductSpace
open ColdStartV13.OUMarkov ColdStartV13.GaussianObservationTwo
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.ExactLMCMixing
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.HeatEntropyDrop
open ColdStartV13.HeatPosteriorUpper ColdStartV13.HeatPosteriorGibbsLSI
open ColdStartV13.HeatShortTimeDrops ColdStartV13.HeatPosteriorLowerOnly
open ColdStartV13.HeatPositiveCurvatureDeBruijn
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Lean Elab Term Meta in
local elab "checked_ou_convex%" : term => do
  let mod := `ColdStartV13.GibbsLowerCurvatureTransport
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `strongConvex_of_hessian))

private theorem smoothed_strongConvex [Nontrivial E] {W : E → ℝ} {h v : ℝ}
    (hW : Continuous W) (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W) (hv : 0 < v) :
    StrongConvexOn univ (h/(1+h*v)) (smoothedPotential (gibbs W) (Real.sqrt v)) := by
  let q := gibbs W
  let : IsProbabilityMeasure q := gibbs_probability hIW
  let r := Real.sqrt v
  have hr := Real.sqrt_pos.mpr hv
  let V := smoothedPotential q r
  have hH : ColdStartV13.CurvatureBridge.HessianBounds V (h/(1+h*v)) (v⁻¹) := by
    intro x u
    constructor
    · simpa only [r,Real.sq_sqrt hv.le] using
        smoothed_gibbs_hessian_lowerOnly hW hIW hh hsc hr x u
    · have he := posterior_hessian_eq q hr x u u
      rw [real_inner_self_eq_norm_sq,show r^2=v from Real.sq_sqrt hv.le] at he
      change fderiv ℝ (fderiv ℝ V) x u u ≤ _
      rw [he]
      exact sub_le_self _ (mul_nonneg (by positivity) (covarianceBilin_self_nonneg u))
  exact checked_ou_convex% (smoothedPotential_contDiff q hr) hH

/-- Heat reduces actual relative KL by the factor (1+h v)⁻¹ against a
continuous h-strongly convex Gibbs reference. The result uses no input
moments. Infinite initial KL gives the vacuous extended bound. -/
theorem heatLaw_klDiv_contraction [Nontrivial E] (p : Measure E) [IsProbabilityMeasure p]
    {W : E → ℝ} {h v : ℝ}
    (hW : Continuous W) (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 < h) (hsc : StrongConvexOn univ h W) (hv : 0 < v) :
    klDiv (heatLaw p v) (heatLaw (gibbs W) v) ≤
      ENNReal.ofReal ((1+h*v)⁻¹)*klDiv p (gibbs W) := by
  let q := gibbs W
  let : IsProbabilityMeasure q := gibbs_probability hIW
  by_cases hK : klDiv p q = ⊤
  · change _ ≤ ENNReal.ofReal ((1+h*v)⁻¹)*klDiv p q
    rw [hK,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))]
    exact le_top
  let r := Real.sqrt v
  let P := heatLaw p v
  let Q := heatLaw q v
  let U := smoothedPotential p r
  let V := smoothedPotential q r
  let a := h/(1+h*v)
  have ha : 0 < a := by dsimp [a]; positivity
  have hP : P = gibbs U := (heatLaw_eq_gibbs_smoothed p hv).2
  have hQ : Q = gibbs V := (heatLaw_eq_gibbs_smoothed q hv).2
  have hCU : ContDiff ℝ 1 U := (smoothedPotential_contDiff p (Real.sqrt_pos.mpr hv)).of_le (by norm_num)
  have hCV : ContDiff ℝ 1 V := (smoothedPotential_contDiff q (Real.sqrt_pos.mpr hv)).of_le (by norm_num)
  have hVS : StrongConvexOn univ a V := smoothed_strongConvex hW hIW hh.le hsc hv
  have hPU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E) :=
    (heatLaw_eq_gibbs_smoothed p hv).1
  have hQV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E) :=
    (heatLaw_eq_gibbs_smoothed q hv).1
  have hL := gibbs_entropyFisherPrinciple (E := E) U V a ha hCU hCV hPU hQV hVS
  have hEq : gibbsFisher U V (gibbs U) = observedFisher p q r := gibbsFisher_smoothed_eq_observed p q hv
  have hLow := ct_heat_lowerOnly p hW hIW hh.le hsc hv hK
  rw [hEq,← hP,← hQ] at hL
  have hL' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLow.1) hL
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hL'
  have hA : h*v*(1/(2*a)) = (1+h*v)*v/2 := by
    dsimp [a]
    field_simp [hh.ne']
  have hB := mul_le_mul_of_nonneg_left hL' (mul_nonneg hh.le hv.le)
  rw [← mul_assoc,hA] at hB
  have hC : (1+h*v)*(klDiv P Q).toReal ≤ (klDiv p q).toReal := by
    have hl := hLow.2
    change (1+h*v)*v/2*(observedFisher p q r).toReal ≤
      (klDiv p q).toReal-(klDiv P Q).toReal at hl
    linarith
  have hfin : klDiv P Q ≠ ⊤ := ne_of_lt ((heatLaw_klDiv_le p q v).trans_lt (lt_top_iff_ne_top.mpr hK))
  change klDiv P Q ≤ ENNReal.ofReal ((1+h*v)⁻¹)*klDiv p q
  rw [← ENNReal.toReal_le_toReal hfin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),inv_mul_eq_div]
  exact (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hC)

/-- The actual independent-Gaussian OU law from the manuscript. -/
def ouLaw (p : Measure E) (t : ℝ) : Measure E :=
  (p.prod (stdGaussian E)).map (ouStep t)

private theorem exp_mul_sqrt {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t)*Real.sqrt (Real.exp (2*t)-1) = Real.sqrt (1-Real.exp (-(2*t))) := by
  have hA : 0 ≤ Real.exp (2*t)-1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hB : 0 ≤ 1-Real.exp (-(2*t)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hE : Real.exp (-t)^2 = Real.exp (-(2*t)) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hs :
      (Real.exp (-t)*Real.sqrt (Real.exp (2*t)-1))^2 = (Real.sqrt (1-Real.exp (-(2*t))))^2 := by
    rw [mul_pow,hE,Real.sq_sqrt hA,Real.sq_sqrt hB,mul_sub,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  exact (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hs

/-- The affine OU law is heat at variance e²ᵗ−1 followed by the exact
post-scaling of the observation. -/
theorem ouLaw_eq_heatLaw (p : Measure E) {t : ℝ} (ht : 0 ≤ t) :
    ouLaw p t = (heatLaw p (Real.exp (2*t)-1)).map (fun y => Real.exp (-t) • y) := by
  rw [ouLaw,heatLaw,Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  change _ = Real.exp (-t) • (z.1 + Real.sqrt (Real.exp (2*t)-1) • z.2)
  rw [ouStep,smul_add,smul_smul,exp_mul_sqrt ht]

/-- Invariance of standard Gaussian under the actual two-coordinate OU
transition, justified by the exact rotation of independent Gaussians. -/
theorem ouLaw_stdGaussian {t : ℝ} (ht : 0 ≤ t) :
    ouLaw (stdGaussian E) t = stdGaussian E := by
  let c := Real.sqrt (1-Real.exp (-(2*t)))
  let d := Real.exp (-t)
  have hd2 : d^2 = Real.exp (-(2*t)) := by
    rw [show d = Real.exp (-t) by rfl,pow_two,← Real.exp_add]
    congr 1
    ring
  have hC : 0 ≤ 1-Real.exp (-(2*t)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hU : c^2+d^2 = 1 := by
    rw [show c^2 = 1-Real.exp (-(2*t)) from Real.sq_sqrt hC,hd2,sub_add_cancel]
  have hr := stdGaussian_prod_rotate (E := E) c d hU
  have he := congrArg (fun μ : Measure (E × E) => μ.map Prod.snd) hr
  rw [Measure.map_map measurable_snd (by fun_prop)] at he
  have heq : Prod.snd ∘ (rotate c d : E × E → E × E) = ouStep t := rfl
  rw [heq] at he
  simpa only [ouLaw,Measure.map_snd_prod,measure_univ,one_smul] using he

/-- v13 (ou), entropy half, without prior moment assumptions. -/
theorem ou_entropy_contraction [Nontrivial E] (p : Measure E) [IsProbabilityMeasure p]
    {t : ℝ} (ht : 0 ≤ t) :
    klDiv (ouLaw p t) (stdGaussian E) ≤ ENNReal.ofReal (Real.exp (-(2*t))) * klDiv p (stdGaussian E) := by
  rcases ht.eq_or_lt with he|ht
  · subst t
    have hz : ouStep (H := E) 0 = Prod.fst := by
      funext x
      simp [ouStep]
    simp [ouLaw,hz]
  let v := Real.exp (2*t)-1
  have hv : 0 < v := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hQ : (stdGaussian E) = gibbs (quadratic (E:=E) 1) := gaussian_eq_gibbs_quadratic
  have h := heatLaw_klDiv_contraction p (W := quadratic (E:=E) 1) (v:=v)
    (by unfold quadratic; fun_prop) (quadratic_integrable (E:=E) one_pos)
    one_pos (quadratic_strongConvex (E:=E) 1) hv
  rw [← hQ] at h
  have hcoef : (1+(1:ℝ)*v)⁻¹ = Real.exp (-(2*t)) := by
    rw [one_mul,show 1+v = Real.exp (2*t) by dsimp [v]; ring,Real.exp_neg]
  rw [hcoef] at h
  have hm : Measurable (fun y : E => Real.exp (-t) • y) := by fun_prop
  let : IsProbabilityMeasure (heatLaw p v) := isProbabilityMeasure_heatLaw p v
  let : IsProbabilityMeasure (heatLaw (stdGaussian E) v) := isProbabilityMeasure_heatLaw (stdGaussian E) v
  have hMap := klDiv_map_le (heatLaw p v) (heatLaw (stdGaussian E) v) hm
  rw [← ouLaw_eq_heatLaw p ht.le,← ouLaw_eq_heatLaw (stdGaussian E) ht.le,
    ouLaw_stdGaussian ht.le] at hMap
  exact hMap.trans h

end
end ColdStartV13.OUEntropy
