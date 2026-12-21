import ColdStartV13.VisitTerminalSourceRelativeDensityCore
import ColdStartV13.PolynomialMoment
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
namespace ColdStartV13.VisitTerminalSourceEntropyFinite
open Set Real MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.RelativeDeBruijn (densityLaw entropyDensity logRatio klDiv_densityLaw_finite)
open ColdStartV13.PolynomialMoment (integrable_one_add_norm_pow)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitTerminalSourceRelativeDensity (haar unpack)
open private entropyDensity_nonneg from ColdStartV13.RelativeDeBruijn
open scoped ENNReal ProbabilityTheory
noncomputable section
local notation "X" => Space
set_option maxHeartbeats 680000

theorem haar_product (d:ℕ):haar d=(volume:Measure (X d)).prod volume:=
  (WithLp.volume_preserving_ofLp (X d) (X d)).map_eq

variable {E:Type*}[NormedAddCommGroup E][MeasurableSpace E][BorelSpace E]

/-- Exact entropy finiteness under the actual old square-exponential moment.
An upper bound on p and a Gaussian lower bound on the reference q suffice;
no lower bound on the old density is needed for the finite KL. -/
theorem of_bounds (m:Measure E)(p q:E→ℝ)(hp:Continuous p)(hq:Continuous q)
    (pp:∀x,0<p x)(pq:∀x,0<q x)[IsProbabilityMeasure (densityLaw m p)][IsProbabilityMeasure (densityLaw m q)]
    (hm:HasMoment (densityLaw m p)){C D b:ℝ}(hD:0<D)(hb:0≤b)
    (pBound:∀x,p x≤C)(qBound:∀x,D*exp (-b*‖x‖^2)≤q x):
    klDiv (densityLaw m p) (densityLaw m q)≠⊤:=by
  have bridge (r:E→ℝ)(mr:Measurable r)(pr:∀x,0≤r x)(g:E→ℝ)
      (ig:Integrable g (densityLaw m r)):Integrable (fun x=>r x*g x) m:=by
    have H:Integrable (fun x=>(ENNReal.ofReal (r x)).toReal • g x) m:=
      (integrable_withDensity_iff_integrable_smul' (μ:=m) mr.ennreal_ofReal
        (ae_of_all _ (fun z=>ENNReal.ofReal_lt_top))).1 ig
    refine H.congr (ae_of_all _ (fun z=>?_))
    change (ENNReal.ofReal (r z)).toReal • g z=r z*g z
    rw [ENNReal.toReal_ofReal (pr z),smul_eq_mul]
  have ip:Integrable p m:=by
    simpa only [mul_one] using bridge p hp.measurable (fun x=>(pp x).le) (fun _=>1) (integrable_const 1)
  have iq:Integrable q m:=by
    simpa only [mul_one] using bridge q hq.measurable (fun x=>(pq x).le) (fun _=>1) (integrable_const 1)
  let B:=|log C|+|log D|+b
  let w:=fun x:E=>B*(1+‖x‖)^2
  have iw:Integrable w (densityLaw m p):=(integrable_one_add_norm_pow hm 2).const_mul B
  have hmW:=bridge p hp.measurable (fun x=>(pp x).le) w iw
  have cE:Continuous (entropyDensity p q):=
    ((hp.mul ((hp.log (fun x=>(pp x).ne')).sub (hq.log (fun x=>(pq x).ne')))).sub hp).add hq
  apply klDiv_densityLaw_finite m p q hp hq pp pq ip iq
  apply (hmW.add iq).mono' cE.aestronglyMeasurable
  apply ae_of_all;intro x
  rw [Real.norm_of_nonneg (entropyDensity_nonneg p q x (pp x) (pq x))]
  have lp:log (p x)≤log C:=Real.log_le_log (pp x) (pBound x)
  have lq:log D-b*‖x‖^2≤log (q x):=by
    calc
      _=log (D*exp (-b*‖x‖^2)):=by rw [Real.log_mul hD.ne' (exp_pos _).ne',log_exp];ring
      _≤_:=Real.log_le_log (by positivity) (qBound x)
  have Hw:logRatio p q x≤w x:=by
    have h₀:1≤(1+‖x‖)^2:=by nlinarith [norm_nonneg x]
    have h₁:‖x‖^2≤(1+‖x‖)^2:=pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    change log (p x)-log (q x)≤B*(1+‖x‖)^2
    dsimp only [B]
    rw [add_mul,add_mul]
    linarith only [lp,lq,le_abs_self (log C),neg_le_abs (log D),
      mul_le_mul_of_nonneg_left h₀ (abs_nonneg (log C)),
      mul_le_mul_of_nonneg_left h₀ (abs_nonneg (log D)),mul_le_mul_of_nonneg_left h₁ hb]
  change p x*logRatio p q x-p x+q x≤p x*w x+q x
  linarith only [mul_le_mul_of_nonneg_left Hw (pp x).le,pp x]
end
end ColdStartV13.VisitTerminalSourceEntropyFinite
#print axioms ColdStartV13.VisitTerminalSourceEntropyFinite.haar_product
#print axioms ColdStartV13.VisitTerminalSourceEntropyFinite.of_bounds

#assert_standard_axioms ColdStartV13.VisitTerminalSourceEntropyFinite.haar_product
#assert_standard_axioms ColdStartV13.VisitTerminalSourceEntropyFinite.of_bounds
