import ColdStartV13.EulerEntropyDissipation
import ColdStartV13.KineticRefreshCurrent
import ColdStartV13.GainSkewRegularity
open private inner_integrable from ColdStartV13.KineticRefreshCurrent
namespace ColdStartV13.VisitFreshSkewEnergy
open MeasureTheory ProbabilityTheory Filter Set Real InnerProductSpace
open scoped Topology NNReal ContDiff RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
omit [MeasurableSpace E] [BorelSpace E] in
/-- A single family of expanding smooth cutoffs, with gradient tending
to zero, used for all three terms of the entropy test. -/
theorem exists_cutoff_family : ∃ (χ : ℕ → E → ℝ) (C : ℝ),
    0 ≤ C ∧ (∀ n, ContDiff ℝ 1 (χ n)) ∧ (∀ n, HasCompactSupport (χ n)) ∧
    (∀ n x, ‖χ n x‖ ≤ 1) ∧ (∀ n x, ‖fderiv ℝ (χ n) x‖ ≤ C/((n:ℝ)+1)) ∧
    (∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) := by
  let b : ContDiffBump (0 : E) := ⟨1,2,zero_lt_one,by norm_num⟩
  let s := fun n : ℕ => 1/((n:ℝ)+1)
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have hs₀ : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let χ := fun n : ℕ => fun x : E => b (s n • x)
  have hc (n : ℕ) : ContDiff ℝ 1 (χ n) := b.contDiff.comp (contDiff_const.smul contDiff_id)
  have hcc (n : ℕ) : HasCompactSupport (χ n) := b.hasCompactSupport.comp_smul (hs n).ne'
  obtain ⟨C,hC⟩ := (b.contDiff (n:=1)).lipschitzWith_of_hasCompactSupport b.hasCompactSupport one_ne_zero
  let k : ℕ → ℝ≥0 := fun n => ⟨s n,(hs n).le⟩
  have hχLip (n : ℕ) : LipschitzWith (C*k n) (χ n) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_mul]
    have hh := hC.norm_sub_le (s n • x) (s n • y)
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hs n).le] at hh
    change ‖b (s n • x)-b (s n • y)‖ ≤ ((C:ℝ)*s n)*‖x-y‖
    simpa only [mul_assoc] using hh
  refine ⟨χ,C,C.coe_nonneg,hc,hcc,?_,?_,?_⟩
  · intro n x
    rw [Real.norm_of_nonneg (b.nonneg' _)]
    exact b.le_one
  · intro n x
    have h := norm_fderiv_le_of_lipschitz ℝ (hχLip n) (x₀:=x)
    change ‖fderiv ℝ (χ n) x‖ ≤ (C:ℝ)*s n at h
    simpa only [s,mul_one_div] using h
  · intro x
    have h := b.continuous.continuousAt.tendsto.comp (hs₀.smul (tendsto_const_nhds (x:=x)))
    have hb : b (0:E) = 1 := b.one_of_mem_closedBall (by simp [b])
    simpa only [Function.comp_def,χ,zero_smul,hb] using h

/-- Tail removal for a derivative work term with a measurable read
and velocity. Both hypotheses are exactly L¹ products; a bounded
full-space score or derivative is not required. -/
theorem cutoff_work_limit {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    {U V : X → E} (hU : Measurable U) (hV : Measurable V)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψV : Integrable (fun x => ‖ψ (U x)‖*‖V x‖) ρ)
    (hdψV : Integrable (fun x => ‖fderiv ℝ ψ (U x)‖*‖V x‖) ρ)
    {χ : ℕ → E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n, ContDiff ℝ 1 (χ n)) (hb : ∀ n x, ‖χ n x‖ ≤ 1)
    (hd : ∀ n x, ‖fderiv ℝ (χ n) x‖ ≤ C/((n:ℝ)+1))
    (hχ : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x, fderiv ℝ (χ n*ψ) (U x) (V x) ∂ρ) atTop
      (𝓝 (∫ x, fderiv ℝ ψ (U x) (V x) ∂ρ)) := by
  let J := fun x => fderiv ℝ ψ (U x) (V x)
  let W := fun n x => fderiv ℝ (χ n*ψ) (U x) (V x)
  have he (n : ℕ) (x : X) : W n x =
      χ n (U x)*J x+ψ (U x)*(fderiv ℝ (χ n) (U x) (V x)) := by
    have h := (((hc n).differentiable (by norm_num) (U x)).hasFDerivAt.mul
      ((hψ.differentiable (by norm_num) (U x)).hasFDerivAt)).fderiv
    unfold W J
    rw [h]
    simp only [add_apply,smul_apply,smul_eq_mul]
  have hDb (n : ℕ) (x : E) : ‖fderiv ℝ (χ n) x‖ ≤ C := by
    refine (hd n x).trans ((div_le_iff₀ (by positivity)).2 ?_)
    nlinarith only [mul_nonneg hC (Nat.cast_nonneg n)]
  let M := fun x => ‖fderiv ℝ ψ (U x)‖*‖V x‖+C*(‖ψ (U x)‖*‖V x‖)
  have hMi : Integrable M ρ := hdψV.add (hψV.const_mul C)
  change Tendsto (fun n => ∫ x, W n x ∂ρ) atTop (𝓝 (∫ x, J x ∂ρ))
  refine tendsto_integral_filter_of_dominated_convergence M ?_ ?_ hMi ?_
  · refine Eventually.of_forall fun n => ?_
    have hdif : Continuous (fderiv ℝ (χ n*ψ)) := ((hc n).mul hψ).continuous_fderiv (by norm_num)
    exact ((isBoundedBilinearMap_apply (𝕜:=ℝ) (F:=ℝ)).continuous.measurable.comp
      ((hdif.measurable.comp hU).prodMk hV)).aestronglyMeasurable
  · refine Eventually.of_forall fun n => Eventually.of_forall fun x => ?_
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have h1 : ‖χ n (U x)‖*‖J x‖ ≤ ‖fderiv ℝ ψ (U x)‖*‖V x‖ :=
      (mul_le_of_le_one_left (norm_nonneg _) (hb _ _)).trans ((fderiv ℝ ψ (U x)).le_opNorm _)
    have h2 : ‖ψ (U x)‖*‖fderiv ℝ (χ n) (U x) (V x)‖ ≤ C*(‖ψ (U x)‖*‖V x‖) := by
      have hh := ((fderiv ℝ (χ n) (U x)).le_opNorm (V x)).trans
        (mul_le_mul_of_nonneg_right (hDb _ _) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (by ring)
    exact add_le_add h1 h2
  · refine Eventually.of_forall fun x => ?_
    simp_rw [he]
    have hzero : Tendsto (fun n => fderiv ℝ (χ n) (U x) (V x)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _) (fun n =>
        ((fderiv ℝ (χ n) (U x)).le_opNorm (V x)).trans
          (mul_le_mul_of_nonneg_right (hd n (U x)) (norm_nonneg _)))
      have hs : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [mul_one_div, mul_zero, zero_mul] using (hs.const_mul C).mul_const ‖V x‖
    simpa only [one_mul,mul_zero,add_zero] using ((hχ (U x)).mul_const (J x)).add
      (hzero.const_mul (ψ (U x)))


theorem stationary_full (γ : Measure E) (V : E→E) (hV : Measurable V)
    (hstat : ∀ g : E→ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∫ x,fderiv ℝ g x (V x) ∂γ = 0)
    (g : E→ℝ) (hg : ContDiff ℝ 1 g) (hi : Integrable (fun a=>‖g a‖*‖V a‖) γ)
    (hi' : Integrable (fun a=>‖fderiv ℝ g a‖*‖V a‖) γ) : ∫ x,fderiv ℝ g x (V x) ∂γ = 0 := by
  obtain ⟨χ,C,hC,hc,hcc,hb,hd,hχ⟩ := exists_cutoff_family (E:=E)
  have h := cutoff_work_limit γ (U:=id) measurable_id hV hg hi hi' hC hc hb hd hχ
  have hn (n : ℕ) : (∫ x, fderiv ℝ (χ n*g) x (V x) ∂γ)=0 :=
    hstat _ ((hc n).mul hg) ((hcc n).mul_right)
  change Tendsto (fun n=>∫ x, fderiv ℝ (χ n*g) x (V x) ∂γ) _ _ at h
  simp only [hn] at h
  exact (tendsto_nhds_unique tendsto_const_nhds h).symm
section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Signed skew energy on the genuine max-norm tape domain; compact test
stationarity suffices. The noncompact product D·Δ is justified by cutoffs. -/
theorem skew_energy (γ : Measure E) (V : E→E) (hV : Measurable V)
    (hstat : ∀ g : E→ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∫ x,fderiv ℝ g x (V x) ∂γ = 0)
    (D Δ dD : E→H) (hD : ContDiff ℝ 1 D) (hΔ : ContDiff ℝ 1 Δ)
    (ha : ∀ a, Δ a=dD a-fderiv ℝ D a (V a))
    (hi : Integrable (fun a=>‖inner ℝ (D a) (Δ a)‖*‖V a‖) γ)
    (hi' : Integrable (fun a=>‖fderiv ℝ (fun z=>inner ℝ (D z) (Δ z)) a‖*‖V a‖) γ)
    (hΔ2 : MemLp Δ 2 γ) (hd2 : MemLp dD 2 γ) (hD2 : MemLp D 2 γ)
    (hVΔ : MemLp (fun a=>fderiv ℝ Δ a (V a)) 2 γ) :
    (∫ a, ‖Δ a‖^2 ∂γ) = (∫ a, inner ℝ (Δ a) (dD a) ∂γ) + ∫ a, inner ℝ (D a) (fderiv ℝ Δ a (V a)) ∂γ := by
  let g := fun a=>inner ℝ (D a) (Δ a)
  have hg : ContDiff ℝ 1 g := hD.inner ℝ hΔ
  have hz := stationary_full γ V hV hstat g hg hi hi'
  have hp (a : E) : fderiv ℝ g a (V a) =
      inner ℝ (Δ a) (dD a)+inner ℝ (D a) (fderiv ℝ Δ a (V a))-‖Δ a‖^2 := by
    have he : fderiv ℝ D a (V a)=dD a-Δ a := by rw [ha a];abel
    rw [show fderiv ℝ g a (V a)=_ from fderiv_inner_apply ℝ (hD.differentiable one_ne_zero a) (hΔ.differentiable one_ne_zero a) (V a),he]
    simp only [inner_sub_left,real_inner_self_eq_norm_sq]
    rw [real_inner_comm (dD a) (Δ a)]
    ring
  simp_rw [hp] at hz
  have hi1 := inner_integrable γ hΔ2 hd2
  have hi2 := inner_integrable γ hD2 hVΔ
  have hi3 : Integrable (fun a=>‖Δ a‖^2) γ := hΔ2.integrable_norm_pow (by norm_num)
  rw [integral_sub (show Integrable (fun a=> inner ℝ (Δ a) (dD a)+inner ℝ (D a) (fderiv ℝ Δ a (V a))) γ from hi1.add hi2) hi3,integral_add hi1 hi2] at hz
  linarith
end
#print axioms stationary_full
#print axioms skew_energy
end
end ColdStartV13.VisitFreshSkewEnergy

