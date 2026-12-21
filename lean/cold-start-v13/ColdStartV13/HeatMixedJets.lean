import ColdStartV13.HeatTail

/-!
# Positive-time Gaussian mixed jets

Gaussian-damped displacement moments have uniformly bounded kernel
derivatives on strictly positive variance windows. This justifies
differentiating the actual score in variance without any moment
assumption on its prior.
-/

namespace ColdStartV13.HeatMixedJets

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.RelativeDeBruijn
open scoped Topology ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def absMoment (p : Measure E) (u : ℝ) (y : E) (n : ℕ) : ℝ :=
  ∫ x, weight u y x*‖x-y‖^n ∂p

def signedMoment (p : Measure E) (u : ℝ) (y e : E) (k : ℕ) : ℝ :=
  ∫ x, weight u y x*inner ℝ e (x-y)*‖x-y‖^(2*k) ∂p

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem monomial_damping (k : ℕ) {u : ℝ} (hu : 0 < u) (y x : E) :
    weight u y x*‖x-y‖^(2*k) ≤ (2*u)^k*(k.factorial : ℝ) := by
  let a := ‖x-y‖^2/(2*u)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hpower : a^k/(k.factorial : ℝ) ≤ Real.exp a := by
    exact Real.pow_div_factorial_le_exp a ha k
  have hprod := mul_le_mul_of_nonneg_left hpower (Real.exp_pos (-a)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hprod
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h₁ : Real.exp (-a)*a^k ≤ (k.factorial : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hf, one_mul] at hprod
    exact hprod
  have hc : a*(2*u)=‖x-y‖^2 := by dsimp [a]; field_simp
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (2*u)^k by positivity)
  rw [mul_assoc, ← mul_pow, hc, ← pow_mul] at h₂
  simpa only [weight, a, neg_div, mul_comm (k.factorial : ℝ)] using h₂

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_odd_le_even (k : ℕ) (x y : E) :
    ‖x-y‖^(2*k+1) ≤ ‖x-y‖^(2*k)+‖x-y‖^(2*(k+1)) := by
  have hz : ‖x-y‖ ≤ 1+‖x-y‖^2 := by nlinarith [sq_nonneg (‖x-y‖-1)]
  have h := mul_le_mul_of_nonneg_left hz (pow_nonneg (norm_nonneg (x-y)) (2*k))
  rw [mul_add, mul_one, ← pow_add] at h
  rw [pow_succ, show 2*(k+1)=2*k+2 by omega]
  exact h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem odd_kernel_le {u b : ℝ} (hu : 0 < u) (hub : u ≤ b) (k : ℕ) (x y : E) :
    weight u y x*‖x-y‖^(2*k+1) ≤
      (2*b)^k*(k.factorial : ℝ)+(2*b)^(k+1)*((k+1).factorial : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (norm_odd_le_even k x y)
    (show 0 ≤ weight u y x from (Real.exp_pos _).le)
  rw [mul_add] at h
  refine h.trans (add_le_add ?_ ?_)
  all_goals
    apply (monomial_damping _ hu y x).trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith only [hub]) _)
      (by positivity)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem inner_kernel_le {u b : ℝ} (hu : 0 < u) (hub : u ≤ b)
    (k : ℕ) (y x e : E) :
    ‖weight u y x*inner ℝ e (x-y)*‖x-y‖^(2*k)‖ ≤
      ‖e‖*((2*b)^k*(k.factorial : ℝ)+(2*b)^(k+1)*((k+1).factorial : ℝ)) := by
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (show 0 ≤ weight u y x from (Real.exp_pos _).le),
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖x-y‖^(2*k))]
  calc
    _ ≤ (weight u y x * (‖e‖ * ‖x-y‖)) * ‖x-y‖^(2*k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm e (x-y))
        (Real.exp_pos _).le) (by positivity)
    _ = ‖e‖*(weight u y x*‖x-y‖^(2*k+1)) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (odd_kernel_le hu hub k x y) (norm_nonneg _)

omit [FiniteDimensional ℝ E] in
private theorem signed_kernel_integrable (p : Measure E) [IsProbabilityMeasure p] {u : ℝ}
    (hu : 0 < u) (k : ℕ) (y e : E) :
    Integrable (fun x => weight u y x*inner ℝ e (x-y)*‖x-y‖^(2*k)) p := by
  have hc : Continuous (fun x => weight u y x*inner ℝ e (x-y)*‖x-y‖^(2*k)) := by
    unfold weight
    fun_prop
  exact (integrable_const _).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x => inner_kernel_le hu (le_refl u) k y x e)

open Lean Elab Term Meta in
local elab "heat_weight_time%" : term => do
  let mod := `ColdStartV13.HeatEquation
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `weight_time_hasDerivAt))

omit [FiniteDimensional ℝ E] in
/-- The time derivative of each actual signed displacement moment. No
finite moments of the unsmoothed prior are assumed. -/
theorem signedMoment_time_hasDerivAt (p : Measure E) [IsProbabilityMeasure p] {u : ℝ}
    (hu : 0 < u) (k : ℕ) (y e : E) :
    HasDerivAt (fun t => signedMoment p t y e k)
      (signedMoment p u y e (k+1)/(2*u^2)) u := by
  let a := u/2
  let b := 2*u
  let s := Set.Ioo a b
  let F := fun (t : ℝ) (x : E) => weight t y x*inner ℝ e (x-y)*‖x-y‖^(2*k)
  let G := fun (t : ℝ) (x : E) => (weight t y x*inner ℝ e (x-y)*‖x-y‖^(2*(k+1)))/(2*t^2)
  let C := ‖e‖*((2*b)^(k+1)*((k+1).factorial : ℝ)+(2*b)^(k+2)*((k+2).factorial : ℝ))
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : s ∈ 𝓝 u := Ioo_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  have hf (t : ℝ) : Continuous (F t) := by unfold F weight; fun_prop
  have hg (t : ℝ) : Continuous (G t) := by unfold G weight; fun_prop
  have hdom : ∀ᵐ x ∂p, ∀ t ∈ s, ‖G t x‖ ≤ C/(2*a^2) := by
    refine Eventually.of_forall fun x t ht => ?_
    have ht' : a < t ∧ t < b := ht
    have htp := ha.trans ht'.1
    have hle := inner_kernel_le htp ht'.2.le (k+1) y x e
    rw [show k+1+1=k+2 by omega] at hle
    change ‖weight t y x*inner ℝ e (x-y)*‖x-y‖^(2*(k+1)) / (2*t^2)‖ ≤ _
    rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 2*t^2)]
    refine (div_le_div_of_nonneg_right hle (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    gcongr
    exact ht'.1.le
  have hdiff : ∀ᵐ x ∂p, ∀ t ∈ s, HasDerivAt (fun v => F v x) (G t x) t := by
    refine Eventually.of_forall fun x t ht => ?_
    have htp := ha.trans (show a<t from ht.1)
    have h := ((heat_weight_time%) htp y x).mul_const (inner ℝ e (x-y)*‖x-y‖^(2*k))
    convert h using 1
    · funext v; dsimp only [F]; ring
    · dsimp only [G]
      rw [show 2*(k+1)=2*k+2 by omega, pow_add]
      ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall fun t => (hf t).aestronglyMeasurable)
    (signed_kernel_integrable p hu k y e) (hg u).aestronglyMeasurable hdom
    (integrable_const (C/(2*a^2))) hdiff).2
  change HasDerivAt (fun t => signedMoment p t y e k)
    (∫ x, (weight u y x*inner ℝ e (x-y)*‖x-y‖^(2*(k+1)))/(2*u^2) ∂p) u at h
  rwa [integral_div] at h


open Lean Elab Term Meta in
local elab "heat_posterior_moments%" : term => do
  let mod := `ColdStartV13.HeatTail
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `posterior_moments))

theorem log_density_directional (p : Measure E) [IsProbabilityMeasure p] {u : ℝ}
    (hu : 0 < u) (y e : E) :
    directional (fun z => Real.log (density p u z)) e y =
      signedMoment p u y e 0 / (u*normalizer p u y) := by
  obtain ⟨hP, hX, hU, _⟩ := (heat_posterior_moments%) p hu y
  let P := posterior p u y
  have hXp : Integrable (fun x : E => x) P := hX.integrable (by norm_num)
  have hinner := integral_inner (𝕜:=ℝ) (hXp.sub (integrable_const y)) e
  change (∫ x, inner ℝ e (x-y) ∂P) =
    inner ℝ e (∫ x, x-y ∂P) at hinner
  rw [integral_sub hXp (integrable_const y), integral_const, probReal_univ, one_smul] at hinner
  have hdiv : (∫ x, inner ℝ e (x-y) ∂P) =
      signedMoment p u y e 0 / normalizer p u y := by
    unfold P
    rw [posterior,signedMoment,integral_tilted,← integral_div]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change (weight u y x/normalizer p u y)*inner ℝ e (x-y) =
      weight u y x*inner ℝ e (x-y)*‖x-y‖^(2*0)/normalizer p u y
    simp only [mul_zero,pow_zero,mul_one,div_eq_mul_inv]
    ring
  have hpt : (fun z => Real.log (density p u z)) = fun z => -potential p u z := by
    ext z
    simp only [potential,neg_neg]
  unfold directional
  rw [hpt,fderiv_fun_neg,neg_apply,hU, ← neg_div, ← inner_neg_left,
    neg_sub,real_inner_comm,← hinner,hdiv]
  ring
  
/-- Exact time derivative of an actual Gaussian-smoothed log-density's
directional score: third moment minus product of first and second
moments, with the explicit heat-time scaling correction. -/
theorem log_density_directional_time_hasDerivAt (p : Measure E) [IsProbabilityMeasure p] {u : ℝ}
    (hu : 0 < u) (y e : E) :
    HasDerivAt (fun t => directional (fun z => Real.log (density p t z)) e y)
      (signedMoment p u y e 1/(2*u^3*normalizer p u y) -
       (signedMoment p u y e 0/normalizer p u y) *
       (1/u^2+(secondIntegral p u y/normalizer p u y)/(2*u^3))) u := by
  let Z := normalizer p u y
  have hz : 0 < Z := by
    have h := (gaussian_density_contDiff_pos p hu).2 y
    have hp : 0 < prefactor E u := by unfold prefactor; positivity
    exact pos_of_mul_pos_right (show 0 < prefactor E u * Z from h) hp.le
  have hnum := signedMoment_time_hasDerivAt p hu 0 y e
  have hd := (hasDerivAt_id' u).mul (normalizer_time_hasDerivAt p hu y)
  have h := hnum.div hd (show u*Z ≠ 0 by positivity)
  have he : (fun t => signedMoment p t y e 0/(t*normalizer p t y)) =ᶠ[𝓝 u]
    (fun t => directional (fun z => Real.log (density p t z)) e y) :=
    Filter.mem_of_superset (Ioi_mem_nhds hu) (fun t ht => (log_density_directional p (show 0 < t from ht) y e).symm)
  have hh := h.congr_of_eventuallyEq he.symm
  convert hh using 1
  change _ = (_ * _ - _ * (_ * _ + _ * _)) / (u*Z)^2
  have hz' : normalizer p u y ≠ 0 := hz.ne'
  simp only [Pi.mul_apply, Nat.zero_add, one_mul, Z]
  field_simp [hu.ne',hz']



omit [FiniteDimensional ℝ E] in
/-- Higher signed kernel moments have polynomial normalized growth. This
theorem is used for the cubic normalized heat-time derivative of the
score. Its proof deliberately uses no tail assumption on the prior. -/
theorem signedMoment_normalized_le (p : Measure E) [IsProbabilityMeasure p]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℕ) (e : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Set.Icc a b, ∀ y,
      |signedMoment p u y e k / normalizer p u y| ≤ C*(growth1 y)^(2*k+1) := by
  obtain ⟨R,hR,hM⟩ := exists_ballMass_pos p
  let B := (4*b)^k*(k.factorial : ℝ)+(4*b)^(k+1)*((k+1).factorial : ℝ)
  let D := 1+2*b/a
  let n := 2*k+1
  have hb := ha.trans_le hab
  have hBp : 0 ≤ B := by unfold B; positivity
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hDa : 2*b/a ≤ D^2 := by
    have hba : 0 ≤ 2*b/a := by positivity
    unfold D
    nlinarith only [sq_nonneg (2*b/a)]
  refine ⟨‖e‖*((D*(1+R))^n+B/ballMass p R), by positivity,?_⟩
  intro u hu y
  have hup := ha.trans_le hu.1
  let r := ‖y‖+R
  let c := Real.exp (-(r^2)/(2*a))
  let I := fun x : E => weight u y x*inner ℝ e (x-y)*‖x-y‖^(2*k)
  have hZ := normalizer_lower_on_window p ha hu.1 hR y
  change ballMass p R*c ≤ normalizer p u y at hZ
  have hZp := (mul_pos hM (Real.exp_pos _)).trans_le hZ
  have hnr := signed_kernel_integrable p hup k y e
  have hnorm_le (x : E) : ‖I x‖ ≤ ‖e‖*(weight u y x*(D*r)^n+B*c) := by
    have hpow (v : ℝ) : ‖weight v y x*inner ℝ e (x-y)*‖x-y‖^(2*k)‖ ≤
        ‖e‖*(weight v y x*‖x-y‖^n) := by
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (show 0 ≤ weight v y x from (Real.exp_pos _).le),
        Real.norm_of_nonneg (by positivity : 0 ≤ ‖x-y‖^(2*k))]
      calc
        _ ≤ (weight v y x * (‖e‖*‖x-y‖))*‖x-y‖^(2*k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs]
              using abs_real_inner_le_norm e (x-y)) (Real.exp_pos _).le) (by positivity)
        _ = _ := by unfold n; rw [pow_succ]; ring
    by_cases hx : ‖x-y‖ ≤ D*r
    · have hs := pow_le_pow_left₀ (norm_nonneg (x-y)) hx n
      have hw := mul_le_mul_of_nonneg_left hs (show 0 ≤ weight u y x from (Real.exp_pos _).le)
      exact (hpow u).trans (mul_le_mul_of_nonneg_left
        (le_trans hw (le_add_of_nonneg_right (by positivity))) (norm_nonneg _))
    · have hd : (2*b/a)*r^2 ≤ ‖x-y‖^2 := by
        have hj := pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hD) (by dsimp [r]; positivity))
          (le_of_not_ge hx) 2
        rw [mul_pow] at hj
        exact (mul_le_mul_of_nonneg_right hDa (sq_nonneg _)).trans hj
      have hv : r^2/(2*a) ≤ ‖x-y‖^2/(4*u) := by
        apply (le_div_iff₀ (show 0 < 4*u by positivity)).2
        have hh := mul_le_mul_of_nonneg_left hu.2 (show 0 ≤ r^2/(2*a)*4 by positivity)
        calc r^2/(2*a)*(4*u) ≤ r^2/(2*a)*4*b := by linarith only [hh]
          _ = (2*b/a)*r^2 := by field_simp; ring
          _ ≤ _ := hd
      have hwc : weight (2*u) y x ≤ c := by
        unfold weight c
        apply Real.exp_le_exp.mpr
        simp only [neg_div]
        apply neg_le_neg
        convert hv using 1
        ring
      have hsplit : weight u y x = weight (2*u) y x*weight (2*u) y x := by
        unfold weight
        rw [← Real.exp_add]
        congr 1
        field_simp [hup.ne']
        ring
      change ‖weight u y x*inner ℝ e (x-y)*‖x-y‖^(2*k)‖ ≤ _
      rw [hsplit, mul_assoc _ _ (inner ℝ e (x-y)), mul_assoc, norm_mul,
        Real.norm_of_nonneg (show 0 ≤ weight (2*u) y x from (Real.exp_pos _).le)]
      have hO := inner_kernel_le (show 0 < 2*u by positivity)
        (show 2*u ≤ 2*b by linarith only [hu.2]) k y x e
      have hB : ‖weight (2*u) y x*inner ℝ e (x-y)*‖x-y‖^(2*k)‖ ≤ ‖e‖*B := by
        unfold B
        convert hO using 1; ring
      calc weight (2*u) y x * _ ≤ c*(‖e‖*B) :=
          mul_le_mul hwc hB (norm_nonneg _) (Real.exp_pos _).le
        _ = ‖e‖*(B*c) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by
          have hd' := zero_le_one.trans hD
          unfold weight
          positivity)) (norm_nonneg _)
  have hiW : Integrable (weight u y) p := by
    have hc : Continuous (weight u y) := by unfold weight; fun_prop
    refine (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ weight u y x from (Real.exp_pos _).le)]
    unfold weight
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hi := integral_mono hnr.norm (((hiW.mul_const ((D*r)^n)).add
      (integrable_const (B*c))).const_mul ‖e‖) hnorm_le
  change (∫ x, ‖I x‖ ∂p) ≤ ∫ x, ‖e‖*(weight u y x*(D*r)^n+B*c) ∂p at hi
  rw [integral_const_mul,integral_add (hiW.mul_const ((D*r)^n)) (integrable_const (B*c)),
    integral_mul_const,integral_const,probReal_univ,one_smul] at hi
  have hp : |signedMoment p u y e k| ≤ ‖e‖*(normalizer p u y*(D*r)^n+B*c) :=
    (norm_integral_le_integral_norm _).trans hi
  rw [abs_div,abs_of_pos hZp]
  apply (div_le_iff₀ hZp).2
  refine hp.trans ?_
  have hD' := zero_le_one.trans hD
  have hX : r ≤ (1+R)*growth1 y := by
    unfold r growth1
    nlinarith only [mul_nonneg hR (norm_nonneg y)]
  have hXn : (D*r)^n ≤ (D*(1+R))^n*(growth1 y)^n := by
    calc (D*r)^n ≤ (D*((1+R)*growth1 y))^n :=
          pow_le_pow_left₀ (mul_nonneg hD' (by dsimp [r]; positivity))
            (mul_le_mul_of_nonneg_left hX hD') n
      _ = _ := by rw [← mul_assoc, mul_pow ((D*(1+R)))]
  have hg : 1 ≤ (growth1 y)^n := by
    unfold growth1
    exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg y)) 
  have hn₁ := mul_le_mul_of_nonneg_left hXn hZp.le
  have hn₂ : B*c ≤ normalizer p u y*(B/ballMass p R*(growth1 y)^n) := by
    have hzc := mul_le_mul_of_nonneg_left hZ (div_nonneg hBp hM.le)
    have hc : B/ballMass p R*(ballMass p R*c) = B*c := by field_simp
    rw [hc,mul_comm (B/ballMass p R)] at hzc
    exact hzc.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (div_nonneg hBp hM.le) hg) hZp.le)
  calc ‖e‖*(normalizer p u y*(D*r)^n+B*c)
      ≤ ‖e‖*(normalizer p u y*((D*(1+R))^n*(growth1 y)^n) +
              normalizer p u y*(B/ballMass p R*(growth1 y)^n)) :=
        mul_le_mul_of_nonneg_left (add_le_add hn₁ hn₂) (norm_nonneg _)
    _ = _ := by unfold n; ring

end
end ColdStartV13.HeatMixedJets
