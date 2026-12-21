import ColdStartV13.HeatEntropyEndpoint
import ColdStartV13.HeatEndpoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Relative Fisher clock and heat-flow log-Sobolev integration

The scalar comparison and exact heat-flow entropy endpoints provide the
last step of a log-Sobolev proof, once a concrete relative Fisher
derivative estimate and its right limit at zero have been established.
Those are deliberately explicit premises, not consequences of this file.
-/
namespace ColdStartV13.FisherClock

open Filter Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open scoped Topology ENNReal

noncomputable section

/-- Clock Fisher rescaling: (I'(t)≤-2hI(t)/(1+ht)) is exactly
monotone decrease of ((1+ht)^2 I(t)). -/
theorem fisher_upper_of_differential {I I' : ℝ → ℝ} {I₀ h : ℝ}
    (hh : 0 ≤ h) (hI : ∀ t > 0, HasDerivAt I (I' t) t)
    (hD : ∀ t > 0, I' t ≤ -(2*h)*I t/(1+h*t))
    (h₀ : Tendsto I (𝓝[Set.Ioi 0] 0) (𝓝 I₀)) {t : ℝ} (ht : 0 < t) :
    I t ≤ I₀/(1+h*t)^2 := by
  let F := fun s : ℝ => (1+h*s)^2 * I s
  let F' := fun s : ℝ => 2*(1+h*s)*h*I s + (1+h*s)^2 * I' s
  have hF (s : ℝ) (hs : 0 < s) : HasDerivAt F (F' s) s := by
    have hn : HasDerivAt (fun x : ℝ => 1+h*x) h s := by
      simpa using ((hasDerivAt_id s).const_mul h).const_add 1
    convert (hn.pow 2).mul (hI s hs) using 1
    norm_num [F']
  have hFn (s : ℝ) (hs : 0 < s) : F' s ≤ 0 := by
    have hp : 0 < 1+h*s := by positivity
    have hh' := (le_div_iff₀ hp).mp (hD s hs)
    have hm := mul_le_mul_of_nonneg_left hh' hp.le
    dsimp only [F']
    nlinarith only [hm]
  have ha : AntitoneOn F (Set.Ioi 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hF s (by simpa only [interior_Ioi, Set.mem_Ioi] using hs)).hasDerivWithinAt)
      (fun s hs => hFn s (by simpa only [interior_Ioi, Set.mem_Ioi] using hs))
  have hF₀ : Tendsto F (𝓝[Set.Ioi 0] 0) (𝓝 I₀) := by
    have hv : ContinuousAt (fun s : ℝ => (1+h*s)^2) 0 := by fun_prop
    have hv' : Tendsto (fun s : ℝ => (1+h*s)^2) (𝓝[Set.Ioi 0] 0) (𝓝 1) := by
      have hnn := hv.continuousWithinAt (s := Set.Ioi 0)
      change Tendsto _ _ (𝓝 ((1+h*0)^2)) at hnn
      simpa only [mul_zero, add_zero, one_pow] using hnn
    simpa only [F, one_mul] using hv'.mul h₀
  have ha' : ∀ᶠ s in 𝓝[Set.Ioi (0 : ℝ)] 0, F t ≤ F s := by
    have hleft : ∀ᶠ s in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < s := self_mem_nhdsWithin
    have hright : ∀ᶠ s in 𝓝[Set.Ioi (0 : ℝ)] 0, s < t :=
      Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)) (fun _ hs => hs)
    filter_upwards [hleft, hright] with s hs hst
    exact ha hs ht hst.le
  have hle := le_of_tendsto_of_tendsto tendsto_const_nhds hF₀ ha'
  exact (le_div_iff₀ (by positivity : 0 < (1+h*t)^2)).2 (by simpa only [F, mul_comm] using hle)

private theorem integral_cap_limit {I₀ h : ℝ} (hh : 0 < h) :
    Tendsto (fun t => (I₀/2)* (t/(1+h*t))) atTop (𝓝 (I₀/(2*h))) := by
  have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have he : (fun t => (I₀/2)*(h+t⁻¹)⁻¹) =ᶠ[atTop] (fun t => (I₀/2)*(t/(1+h*t))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hp : 0 < 1+h*t := by positivity
    have hden : 0 < h+t⁻¹ := by positivity
    field_simp [hh.ne', ht.ne', hp.ne', hden.ne']
    ring
  apply (tendsto_congr' he).1
  have hd : Tendsto (fun t : ℝ => h+t⁻¹) atTop (𝓝 h) := by
    simpa only [add_zero] using hi.const_add h
  have hc := (hd.inv₀ hh.ne').const_mul (I₀/2)
  convert hc using 1
  field_simp [hh.ne']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The exact untruncated KL–Fisher constant follows from relative Fisher
decay plus the actual zero and infinite heat-time endpoints. -/
theorem kl_le_of_heat_relativeFisher_upper (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (fun x : E => x) 2 p) (hq : MemLp (fun x : E => x) 2 q)
    (hfin : klDiv p q ≠ ⊤) {h I₀ : ℝ} (hh : 0 < h)
    (hI : ∀ t > 0, relativeFisher p q t ≤ I₀/(1+h*t)^2) :
    (klDiv p q).toReal ≤ I₀/(2*h) := by
  let D := fun t => (klDiv (heatLaw p t) (heatLaw q t)).toReal
  let F := fun t => D t+(I₀/2)*(t/(1+h*t))
  let F' := fun t => -(relativeFisher p q t)/2+(I₀/2)/(1+h*t)^2
  have hf (t : ℝ) (ht : 0 < t) : HasDerivAt F (F' t) t := by
    have hd : HasDerivAt D (-(relativeFisher p q t)/2) t :=
      (gaussian_relative_deBruijn_law p q hp hq ht).2
    have hden : 0 < 1+h*t := by positivity
    have hn : HasDerivAt (fun x : ℝ => 1+h*x) h t := by
      simpa using ((hasDerivAt_id t).const_mul h).const_add 1
    have hratio : HasDerivAt (fun x : ℝ => x/(1+h*x)) (1/(1+h*t)^2) t := by
      convert (hasDerivAt_id t).div hn hden.ne' using 1
      · rfl
      · simp only [id_eq, one_mul]
        congr 1
        ring
    convert hd.add (hratio.const_mul (I₀/2)) using 1
    simp only [F']
    ring
  have hf' (t : ℝ) (ht : 0 < t) : 0 ≤ F' t := by
    dsimp only [F']
    rw [show (I₀/2)/(1+h*t)^2 = (I₀/(1+h*t)^2)/2 by ring]
    linarith only [hI t ht]
  have hm : MonotoneOn F (Set.Ioi 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (by simpa only [interior_Ioi, Set.mem_Ioi] using ht)).hasDerivWithinAt)
      (fun t ht => hf' t (by simpa only [interior_Ioi, Set.mem_Ioi] using ht))
  have hinftyD : Tendsto D atTop (𝓝 0) := by
    have hnz : (0:ℝ≥0∞) ≠ ⊤ := ENNReal.zero_ne_top
    simpa only [D, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal hnz).tendsto.comp (HeatEntropyEndpoint.tendsto_heatLaw_klDiv_atTop p q hp hq)
  have hinftyF : Tendsto F atTop (𝓝 (I₀/(2*h))) := by
    simpa only [F, zero_add] using hinftyD.add (integral_cap_limit hh : Tendsto _ _ _)
  have ht0 : D 0 = (klDiv p q).toReal := by
    simp [D, heatLaw, Measure.map_fst_prod]
  have hc : ContinuousAt F 0 := by
    have hd := continuousAt_heatLaw_klDiv_toReal_zero p q hfin
    apply hd.add
    apply continuousAt_const.mul
    exact continuousAt_id.div (by fun_prop) (by simp)
  have hF0 : Tendsto F (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 ((klDiv p q).toReal)) := by
    have he : F 0 = (klDiv p q).toReal := by simp [F, ht0]
    have hf' := hc.continuousWithinAt (s := Set.Ioi (0:ℝ))
    change Tendsto F _ (𝓝 (F 0)) at hf'
    simpa only [he] using hf'
  have hpoint (t : ℝ) (ht : 0 < t) : F t ≤ I₀/(2*h) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hinftyF
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hm ht (ht.trans_le hs) hs
  apply le_of_tendsto_of_tendsto hF0 tendsto_const_nhds
  have hh' : ∀ᶠ t in 𝓝[Set.Ioi (0:ℝ)] 0, t ∈ Set.Ioi (0:ℝ) := self_mem_nhdsWithin
  exact hh'.mono fun t ht => hpoint t ht

/-- Checked endpoint integration, with the genuinely missing positive-time
Fisher evolution and initial Fisher upper limit explicitly retained. -/
theorem kl_le_of_heat_relativeFisher_differential (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (fun x : E => x) 2 p) (hq : MemLp (fun x : E => x) 2 q)
    (hfin : klDiv p q ≠ ⊤) {h I₀ : ℝ} (hh : 0 < h)
    (J : ℝ → ℝ) (hI : ∀ t > 0, HasDerivAt (relativeFisher p q) (J t) t)
    (hj : ∀ t > 0, J t ≤ -(2*h)*relativeFisher p q t/(1+h*t))
    (h₀ : Tendsto (relativeFisher p q) (𝓝[Set.Ioi 0] 0) (𝓝 I₀)) :
    (klDiv p q).toReal ≤ I₀/(2*h) :=
  kl_le_of_heat_relativeFisher_upper p q hp hq hfin hh fun _ ht =>
    fisher_upper_of_differential hh.le hI hj h₀ ht

end
end ColdStartV13.FisherClock
