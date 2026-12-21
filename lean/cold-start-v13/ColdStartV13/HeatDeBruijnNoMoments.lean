import ColdStartV13.HeatFisherDominatedLimit

/-!
# Actual two-sided relative de Bruijn without prior moments

At any strictly positive time, the short-time inequalities squeeze both
secants by the true Fisher energies at their endpoints. Genuine two-sided
Fisher continuity then gives the same derivative from both sides, also
when the reference has zero uniform lower curvature.
-/

namespace ColdStartV13.HeatDeBruijnNoMoments

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.GibbsCurvature ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.HeatShortTimeDrops ColdStartV13.HeatFisherDominatedLimit
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Both signed secant estimates on any strictly positive pair of times. -/
theorem heat_slope_bounds (p : Measure E) [IsProbabilityMeasure p]
    {W : E → ℝ} {h t u : ℝ}
    (hW : Continuous W) (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W)
    (ht : 0 < t) (htu : t < u) (hK : klDiv p (gibbs W) ≠ ∞) :
    let D := fun v => (klDiv (heatLaw p v) (heatLaw (gibbs W) v)).toReal
    let I := relativeFisher p (gibbs W);
    -(I t)/2 ≤ slope D t u ∧ slope D t u ≤ -(I u)/2 := by
  intro D I
  have hs : 0 < u-t := sub_pos.mpr htu
  obtain ⟨hLo,hUp⟩ := ct_heat_shortTime_drops p hW hIW hh hsc ht hs hK
  let a := h/(1+h*t)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hC₁ : 1 ≤ 1+a*(u-t) := le_add_of_nonneg_right (mul_nonneg ha hs.le)
  have he : t+(u-t) = u := by ring
  change (1+a*(u-t))*(u-t)/2*I (t+(u-t)) ≤ D t-D (t+(u-t)) at hLo
  change D t-D (t+(u-t)) ≤ (u-t)/(2*(1+a*(u-t)))*I t at hUp
  rw [he] at hLo hUp
  have hC₂ : (u-t)/2 ≤ (1+a*(u-t))*(u-t)/2 :=
    div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right hC₁ hs.le) (by norm_num)
  have hC₃ : (u-t)/(2*(1+a*(u-t))) ≤ (u-t)/2 := by
    apply div_le_div_of_nonneg_left hs.le (by norm_num)
    linarith
  have hI (t : ℝ) : 0 ≤ I t := integral_nonneg (fun _ => sq_nonneg _)
  have hLo' := (mul_le_mul_of_nonneg_right hC₂ (hI u)).trans hLo
  have hUp' := hUp.trans (mul_le_mul_of_nonneg_right hC₃ (hI t))
  constructor
  · rw [slope_def_field,le_div_iff₀ hs]
    linarith only [hUp',show -(I t)/2*(u-t) = -((u-t)/2*I t) by ring]
  · rw [slope_def_field,div_le_iff₀ hs]
    linarith only [hLo',show -(I u)/2*(u-t) = -((u-t)/2*I u) by ring]

/-- The full HasDerivAt statement at all positive times; no assumption on
the first, second, or fourth moment of the original numerator. -/
theorem relative_deBruijn_noMoments (p : Measure E) [IsProbabilityMeasure p]
    {W : E → ℝ} {h t : ℝ} (hW : Continuous W)
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W)
    (ht : 0 < t) (hK : klDiv p (gibbs W) ≠ ∞) :
    HasDerivAt (fun u => (klDiv (heatLaw p u) (heatLaw (gibbs W) u)).toReal)
      (-(relativeFisher p (gibbs W) t)/2) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  let D := fun u => (klDiv (heatLaw p u) (heatLaw (gibbs W) u)).toReal
  let J := fun u => -(relativeFisher p (gibbs W) u)/2
  have hJ : Tendsto J (𝓝[≠] t) (𝓝 (J t)) :=
    ((relativeFisher_continuousAt_noMoments p hW hIW hh hsc ht hK).neg.div_const 2).tendsto.mono_left
      nhdsWithin_le_nhds
  have hBound : ∀ᶠ u in 𝓝[≠] t, min (J t) (J u) ≤ slope D t u ∧
      slope D t u ≤ max (J t) (J u) := by
    have hPos := (Ioi_mem_nhds ht : Ioi (0:ℝ) ∈ 𝓝 t)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hPos,self_mem_nhdsWithin] with u hu hu'
    have hNe : u ≠ t := hu'
    rcases lt_or_gt_of_ne hNe with hLt | hGt
    · rw [slope_comm]
      exact ⟨(min_le_right _ _).trans (heat_slope_bounds p hW hIW hh hsc hu hLt hK).1,
        (heat_slope_bounds p hW hIW hh hsc hu hLt hK).2.trans (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans (heat_slope_bounds p hW hIW hh hsc ht hGt hK).1,
        (heat_slope_bounds p hW hIW hh hsc ht hGt hK).2.trans (le_max_right _ _)⟩
  have hmin : Tendsto (fun u => min (J t) (J u)) (𝓝[≠] t) (𝓝 (J t)) := by
    simpa only [min_self] using (tendsto_const_nhds (x:=J t)).min hJ
  have hmax : Tendsto (fun u => max (J t) (J u)) (𝓝[≠] t) (𝓝 (J t)) := by
    simpa only [max_self] using (tendsto_const_nhds (x:=J t)).max hJ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax (hBound.mono (fun _ h => h.1))
    (hBound.mono (fun _ h => h.2))


/-- The exact integrated identity from the unsmoothed laws at time zero.
The initial Fisher may be infinite; the actual positive-time Fisher is
interval integrable by the derivative and true KL continuity at zero. -/
theorem relative_deBruijn_integrated_zero_noMoments (p : Measure E) [IsProbabilityMeasure p]
    {W : E → ℝ} {h v : ℝ} (hW : Continuous W)
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W)
    (hv : 0 < v) (hK : klDiv p (gibbs W) ≠ ∞) :
    IntervalIntegrable (relativeFisher p (gibbs W)) volume 0 v ∧
      (klDiv p (gibbs W)).toReal - (klDiv (heatLaw p v) (heatLaw (gibbs W) v)).toReal =
        (∫ u in 0..v, relativeFisher p (gibbs W) u)/2 := by
  let q := gibbs W
  let : IsProbabilityMeasure q := gibbs_probability hIW
  let g : ℝ → ℝ := fun u => -(klDiv (heatLaw p u) (heatLaw q u)).toReal
  have hderiv (u : ℝ) (hu : 0 < u) : HasDerivAt g (relativeFisher p q u/2) u := by
    have hz := (relative_deBruijn_noMoments p hW hIW hh hsc hu hK).neg
    change HasDerivAt g (-(-(relativeFisher p q u)/2)) u at hz
    rwa [neg_div,neg_neg] at hz
  have hc : ContinuousOn g (Icc 0 v) := by
    intro u hu
    rcases hu.1.eq_or_lt with h0 | hpos
    · subst u
      exact ((continuousAt_heatLaw_klDiv_toReal_zero p q hK).neg).continuousWithinAt
    · exact (hderiv u hpos).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun u => relativeFisher p q u/2) volume 0 v := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g:=g)
    · rwa [uIcc_of_le hv.le]
    · simpa only [min_eq_left hv.le,max_eq_right hv.le] using fun u (hu : u ∈ Ioo 0 v) =>
        hderiv u hu.1
    · intro u _
      exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  have he : (∫ u in 0..v, relativeFisher p q u/2) = g v-g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.le hc (fun u hu => hderiv u hu.1) hi
  refine ⟨?_,?_⟩
  · convert hi.const_mul (2:ℝ) using 1
    ext u
    ring
  · rw [intervalIntegral.integral_div] at he
    simpa [g,heatLaw_zero,sub_eq_add_neg,add_comm] using he.symm

end
end ColdStartV13.HeatDeBruijnNoMoments
