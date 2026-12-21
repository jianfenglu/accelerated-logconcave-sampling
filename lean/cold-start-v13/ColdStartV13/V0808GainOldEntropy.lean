import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitObservedPhaseTwoSided
import ColdStartV13.VisitObservedGaussianLower
import ColdStartV13.VisitComplementDensity
import ColdStartV13.VisitJointPhaseDensityPullback
import ColdStartV13.HeatEndpoint
import ColdStartV13.ExponentialSquareMoment
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Finite old-phase KL on the original β=1 law. This is only the
quadratic entropy envelope, with no position-score or terminal
post-chart imports. Use the actual observed density at β=1 and the
exact original exponential moment. -/
namespace ColdStartV13.V0808GainOldEntropy
open Set Real MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw observeMomentum)
open ColdStartV13.VisitObservedPhaseTwoSided (actual_observed_two_sided)
open ColdStartV13.VisitObservedGaussianLower (gaussian_lower)
open ColdStartV13.VisitJointPhaseDensityPullback (map_density_pullback)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.RelativeDeBruijn (densityLaw entropyDensity logRatio klDiv_densityLaw_finite)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos stdDensity_contDiff pairDensity densityLaw_prod_stdGaussian)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.HeatTail (heatLaw heatLaw_eq_densityLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
open private entropyDensity_nonneg from ColdStartV13.RelativeDeBruijn
open scoped ENNReal ContDiff
noncomputable section

private theorem quadratic {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} (hμ : HasMoment μ) :
    Integrable (fun x => (1+‖x‖)^2) μ := by
  obtain ⟨a,ha,hA⟩ := hμ
  let C := (2/a)^2*((2:ℕ).factorial:ℝ)*Real.exp a
  refine (hA.const_mul C).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1+‖x‖)^2)]
  have hbase : 1+‖x‖ ≤ (2/a)*(a+a*‖x‖^2) := by
    have h : (2/a)*(a+a*‖x‖^2)=2+2*‖x‖^2 := by field_simp [ha.ne']
    rw [h]
    nlinarith [sq_nonneg (‖x‖-1)]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖x‖) hbase 2
  rw [mul_pow] at hpow
  have hfac : 0 < ((2:ℕ).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos 2
  have hE := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (a+a*‖x‖^2) (by positivity) 2)
  rw [Real.exp_add] at hE
  exact hpow.trans ((mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq (by unfold C;ring))

theorem bounded_KL {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (m : Measure E) (p q : E→ℝ) (hp : Continuous p) (hq : Continuous q)
    (pp : ∀x,0<p x) (pq : ∀x,0<q x)
    [IsProbabilityMeasure (densityLaw m p)] [IsProbabilityMeasure (densityLaw m q)]
    (hm : HasMoment (densityLaw m p)) {C D b : ℝ} (hD : 0<D) (hb : 0≤b)
    (pBound : ∀x,p x≤C) (qBound : ∀x,D*exp (-b*‖x‖^2)≤q x) :
    klDiv (densityLaw m p) (densityLaw m q)≠⊤ := by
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
  have iw:Integrable w (densityLaw m p):=(quadratic hm).const_mul B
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

theorem actual {d rows : ℕ} {q L : ℝ} (F : Frame rows q L (Space d))
    (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (hist : ℕ→ℝ×ℝ) (step : ℕ)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] :
    klDiv (phaseLaw F depth ξ hist (step+1))
      ((heatLaw μ 1).prod (stdGaussian (Space d)))≠⊤ := by
  let X := Space d
  let Λ := phaseLaw F depth ξ hist (step+1)
  let ν := heatLaw μ 1
  let T := WithLp.prodContinuousLinearEquiv 2 ℝ X X
  let S := X×X
  let m : Measure S := (volume : Measure X).prod (volume : Measure X)
  let P := density μ 1
  let Q : S→ℝ := pairDensity P
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ hist (step+1)).1
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw μ 1
  have unit : momentumObservedLaw Λ 1 (sqrt (1-(1:ℝ)^2))=Λ := by
    rw [show sqrt (1-(1:ℝ)^2)=0 by norm_num,momentumObservedLaw]
    have he : observeMomentum (E:=X) 1 0=Prod.fst := by funext z;simp [observeMomentum]
    rw [he,measurePreserving_fst.map_eq]
  obtain ⟨hLaw,hf,hfP,_,C,c,_,_,hC,hc,_,_,hUp,_⟩ :=
    actual_observed_two_sided F depth hξ hist step (β:=1) zero_le_one le_rfl
  rw [unit] at hLaw
  have capture {f : Joint X→ℝ} (h : Λ.map (WithLp.toLp 2)=densityLaw volume f) :
      ∃ g,Λ.map (WithLp.toLp 2)=densityLaw volume g ∧ g=f := ⟨f,h,rfl⟩
  obtain ⟨f,hLf,hEq⟩ := capture hLaw
  rw [←hEq] at hf hfP hUp
  let unpack (g : Joint X→ℝ) : S→ℝ := g ∘ T.symm
  have extract (h : Λ.map (WithLp.toLp 2)=densityLaw volume f) :
      Λ=densityLaw m (unpack f) := by
    have hm := congrArg (Measure.map T) h
    change (Λ.map T.symm).map T=(densityLaw volume f).map T at hm
    rw [Measure.map_map T.continuous.measurable T.symm.continuous.measurable,
      show (T : Joint X→S) ∘ T.symm=id from funext T.apply_symm_apply,Measure.map_id] at hm
    rw [hm]
    have hM := (hf.continuous.comp T.symm.continuous).measurable.ennreal_ofReal
    have hDensity := map_density_pullback (volume : Measure (Joint X)) T.continuous.measurable hM
    change (densityLaw volume f).map T=densityLaw m (unpack f)
    have hT : (volume : Measure (Joint X)).map T=m :=
      (WithLp.volume_preserving_ofLp X X).map_eq
    have hComp : (fun y : S=>ENNReal.ofReal (unpack f y)) ∘ T=
        (fun y : Joint X=>ENNReal.ofReal (f y)) := by
      funext y
      simp [unpack]
    rw [hT,hComp] at hDensity
    exact hDensity
  have eF := extract hLf
  obtain ⟨qC,qP⟩ := gaussian_density_contDiff_pos μ (zero_lt_one : (0:ℝ)<1)
  have eQ : ν.prod (stdGaussian X)=densityLaw m Q := by
    rw [show ν=densityLaw volume P from heatLaw_eq_densityLaw μ zero_lt_one]
    exact densityLaw_prod_stdGaussian P qC.continuous.measurable (fun x=>(qP x).le)
  let : IsProbabilityMeasure (densityLaw m (unpack f)) := eF ▸ (inferInstanceAs (IsProbabilityMeasure Λ))
  let : IsProbabilityMeasure (densityLaw m Q) := eQ ▸ (inferInstanceAs (IsProbabilityMeasure (ν.prod (stdGaussian X))))
  have hM := (phaseLaw_hasMoment F depth ξ hist (step+1)).2
  let G := ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ X
  have hG : 0<G := by dsimp [G];positivity [Real.pi_pos]
  obtain ⟨D,b,hD,hb,hLo⟩ := gaussian_lower μ (zero_lt_one : (0:ℝ)<1)
  have hQ (z : S) : D*G*exp (-(b+1/2)*‖z‖^2)≤Q z := by
    have hfst : ‖z.1‖^2≤‖z‖^2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left ..) 2
    have hsnd : ‖z.2‖^2≤‖z‖^2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) 2
    have he : stdDensity z.2=G*exp (-(1/2:ℝ)*‖z.2‖^2) := by
      change G*exp (-‖z.2‖^2/2)=_
      exact congrArg (fun y : ℝ=>G*exp y) (by ring)
    change _≤P z.1*stdDensity z.2
    rw [he]
    calc
      _≤D*G*exp (-b*‖z.1‖^2+(-(1/2:ℝ))*‖z.2‖^2) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (by nlinarith only [mul_le_mul_of_nonneg_left hfst hb.le,hsnd])) (mul_nonneg hD.le hG.le)
      _=(D*exp (-b*‖z.1‖^2))*(G*exp (-(1/2:ℝ)*‖z.2‖^2)) := by rw [exp_add];ring
      _≤_:=mul_le_mul_of_nonneg_right (hLo z.1) (by positivity)
  have hup (z : S) : unpack f z ≤ C := by
    have he : exp (-c*‖T.symm z‖^2)≤1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
    exact (hUp (T.symm z)).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he hC.le)
  have h := bounded_KL m (unpack f) Q (hf.continuous.comp T.symm.continuous)
    ((qC.continuous.comp continuous_fst).mul (stdDensity_contDiff.continuous.comp continuous_snd))
    (fun z=>hfP (T.symm z)) (fun z=>mul_pos (qP z.1) (stdDensity_pos z.2))
    (eF ▸ hM) (mul_pos hD hG) (by positivity) hup hQ
  rw [←eF,←eQ] at h
  exact h

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainOldEntropy.actual
end
end ColdStartV13.V0808GainOldEntropy
