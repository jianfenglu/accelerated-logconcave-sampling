import ColdStartV13.FisherHeatEvolution

/-!
# Positive-time Fisher comparison and heat entropy dissipation

The actual Gibbs Fisher differential gives monotonicity of its
curvature-rescaled clock. Running the comparison backward yields the
lower entropy-drop bound without assuming a Fisher limit at zero.
For log-Sobolev itself it suffices to establish an upper right limit of
the initial Fisher clock; no two-sided zero-endpoint limit is needed.
-/

namespace ColdStartV13.FisherHeatConsequences

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.FisherClock
open ColdStartV13.FisherHeatEvolution ColdStartV13.GibbsCurvature
open scoped Topology ENNReal

noncomputable section

theorem fisherClock_antitone {I : ℝ → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hI : ∀ t > 0, ∃ d : ℝ, HasDerivAt I d t ∧ d ≤ -(2*m)*I t/(1+m*t)) :
    AntitoneOn (fun t => (1+m*t)^2*I t) (Ioi 0) := by
  choose J hJ hD using hI
  let F := fun t => (1+m*t)^2*I t
  let F' := fun t => if ht : 0 < t then 2*(1+m*t)*m*I t+(1+m*t)^2*J t ht else 0
  have hF (t : ℝ) (ht : 0 < t) : HasDerivAt F (F' t) t := by
    rw [show F' t = _ from dite_eq_left ht]
    have hn : HasDerivAt (fun x : ℝ => 1+m*x) m t := by
      simpa using ((hasDerivAt_id t).const_mul m).const_add 1
    convert (hn.pow 2).mul (hJ t ht) using 1
    norm_num [F']
  have hF' (t : ℝ) (ht : 0 < t) : F' t ≤ 0 := by
    have hpos : 0 < 1+m*t := by positivity
    have hb := (le_div_iff₀ hpos).mp (hD t ht)
    have h := mul_le_mul_of_nonneg_left hb hpos.le
    dsimp only [F']
    rw [dite_eq_left ht]
    nlinarith only [h]
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hF t (by simpa only [interior_Ioi,mem_Ioi] using ht)).hasDerivWithinAt)
    (fun t ht => hF' t (by simpa only [interior_Ioi,mem_Ioi] using ht))

theorem fisher_upper_of_eventual_upper_clock {I : ℝ → ℝ} {m I₀ : ℝ} (hm : 0 ≤ m)
    (hI : ∀ t > 0, ∃ d : ℝ, HasDerivAt I d t ∧ d ≤ -(2*m)*I t/(1+m*t))
    (hzero : ∀ ε > 0, ∀ᶠ s in 𝓝[Ioi (0:ℝ)] 0, (1+m*s)^2*I s ≤ I₀+ε)
    {t : ℝ} (ht : 0 < t) :
    I t ≤ I₀/(1+m*t)^2 := by
  have ha := fisherClock_antitone hm hI
  apply (le_div_iff₀ (by positivity : 0 < (1+m*t)^2)).2
  rw [mul_comm]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hs : ∀ᶠ s in 𝓝[Ioi (0:ℝ)] 0, s < t :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)
  have H : ∀ᶠ s in 𝓝[Ioi (0:ℝ)] 0, (1+m*t)^2*I t ≤ I₀+ε := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0), hs, hzero ε hε] with s hp hst hz
    exact (ha hp ht hst.le).trans hz
  exact H.exists.choose_spec

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {ι : Type*} [Fintype ι]

theorem gaussian_gibbs_LSI_of_rightFisher_upper (basis : OrthonormalBasis ι ℝ E)
    (p : Measure E) [IsProbabilityMeasure p] {U : E → ℝ} {m L I₀ : ℝ}
    (hm : 0 < m) (hmL : m ≤ L) (hp : MemLp (fun x : E => x) 4 p)
    (hq : MemLp (fun x : E => x) 2 (gibbs U)) (hfin : klDiv p (gibbs U) ≠ ⊤)
    (hsc : StrongConvexOn Set.univ m U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ L*‖x-y‖)
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hzero : ∀ ε > 0, ∀ᶠ s in 𝓝[Ioi (0:ℝ)] 0,
      (1+m*s)^2*relativeFisher p (gibbs U) s ≤ I₀+ε) :
    (klDiv p (gibbs U)).toReal ≤ I₀/(2*m) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  apply kl_le_of_heat_relativeFisher_upper p (gibbs U) (hp.mono_exponent (by norm_num)) hq hfin hm
  intro v hv
  exact fisher_upper_of_eventual_upper_clock hm.le
    (fun t ht => gaussian_relativeFisher_gibbs_differential basis p hp hm hmL ht hsc hd hLip hi)
    hzero hv

/-- The lower entropy-drop direction of v13 Eq. (ct-heat) for an
actual strongly convex C¹,¹ Gibbs reference and a finite-fourth-moment
numerator. No initial Fisher information or limit is required. -/
theorem gaussian_gibbs_entropy_drop_lower (basis : OrthonormalBasis ι ℝ E)
    (p : Measure E) [IsProbabilityMeasure p] {U : E → ℝ} {m L v : ℝ}
    (hm : 0 < m) (hmL : m ≤ L) (hv : 0 < v) (hp : MemLp (fun x : E => x) 4 p)
    (hq : MemLp (fun x : E => x) 2 (gibbs U)) (hfin : klDiv p (gibbs U) ≠ ⊤)
    (hsc : StrongConvexOn Set.univ m U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ L*‖x-y‖)
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E)) :
    (1/2:ℝ)*(1+m*v)*v*relativeFisher p (gibbs U) v ≤
      (klDiv p (gibbs U)).toReal-(klDiv (heatLaw p v) (heatLaw (gibbs U) v)).toReal := by
  let q := gibbs U
  let : IsProbabilityMeasure q := gibbs_probability hi
  let I := relativeFisher p q
  let F := fun x : ℝ => (1+m*v)^2*I v*(x/(1+m*x))
  let G := fun x : ℝ => (1+m*v)^2*I v/(1+m*x)^2
  have ha := fisherClock_antitone hm.le
    (fun t ht => gaussian_relativeFisher_gibbs_differential basis p hp hm hmL ht hsc hd hLip hi)
  have hGI : ∀ x ∈ Ioo 0 v, G x ≤ I x := by
    intro x hx
    change (1+m*v)^2*I v/(1+m*x)^2 ≤ I x
    exact (div_le_iff₀ (by have := hx.1; positivity)).2
      ((ha hx.1 hv hx.2.le).trans_eq (mul_comm _ _))
  have hD (x : ℝ) (hx : x ∈ Icc 0 v) : HasDerivAt F (G x) x := by
    have hden : 0 < 1+m*x := by have := hx.1; positivity
    have hn : HasDerivAt (fun y : ℝ => 1+m*y) m x := by
      simpa using ((hasDerivAt_id x).const_mul m).const_add 1
    have hratio : HasDerivAt (fun y : ℝ => y/(1+m*y)) (1/(1+m*x)^2) x := by
      convert (hasDerivAt_id x).div hn hden.ne' using 1
      · rfl
      · simp only [id_eq,one_mul]
        congr 1
        ring
    convert hratio.const_mul ((1+m*v)^2*I v) using 1
    unfold G
    ring
  have hGC : ContinuousOn G (Icc 0 v) := by
    unfold G
    refine continuousOn_const.div (by fun_prop) ?_
    intro x hx
    exact ne_of_gt (show 0 < (1+m*x)^2 by have := hx.1; positivity)
  obtain ⟨hII,hEntropy⟩ := gaussian_relative_deBruijn_integrated_zero p q
    (hp.mono_exponent (by norm_num)) hq hfin hv
  have hGi : IntervalIntegrable G volume 0 v := hGC.intervalIntegrable_of_Icc hv.le
  have hGle := intervalIntegral.integral_mono_on_of_le_Ioo hv.le hGi hII hGI
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hD x (by rwa [uIcc_of_le hv.le] at hx)) hGi] at hGle
  have hFG : F v-F 0 = (1+m*v)*v*I v := by
    have hz : 0 < 1+m*v := by positivity
    unfold F
    simp only [zero_div,mul_zero,sub_zero]
    field_simp [hz.ne']
  rw [hFG] at hGle
  change _ ≤ (klDiv p q).toReal-(klDiv (heatLaw p v) (heatLaw q v)).toReal
  rw [hEntropy]
  change (1/2:ℝ)*(1+m*v)*v*I v ≤ _
  linarith only [hGle]

end
end ColdStartV13.FisherHeatConsequences
