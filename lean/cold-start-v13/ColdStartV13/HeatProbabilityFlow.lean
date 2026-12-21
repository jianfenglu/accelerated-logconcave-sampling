import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatFlowVelocityTime
import ColdStartV13.GainGlobal

/-!
# Actual reference heat-flow trajectories and contractive inverses

The Gaussian-smoothed score gives the actual velocity at every positive
time and extends to the original initial score at zero. A coherent
family of spatial bijections solves this precise ODE, with globally
1-Lipschitz inverses. This is the pathwise part of v13's reverse-heat
argument; identifying the pushforward law is a separate statement.
-/
namespace ColdStartV13.HeatProbabilityFlow
open Set Filter Topology MeasureTheory InnerProductSpace
open ColdStartV13.HeatFlowVelocity ColdStartV13.HeatFlowVelocityTime ColdStartV13.GainGlobal
open scoped NNReal RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem monotone_field_expands {a b : ℝ} (f : ℝ → E → E)
    (hmono : ∀ t ∈ Icc a b, ∀ x y, 0 ≤ inner ℝ (f t x - f t y) (x-y))
    {α β : ℝ → E}
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t)
    (hβ : ∀ t ∈ Icc a b, HasDerivWithinAt β (f t (β t)) (Icc a b) t) :
    MonotoneOn (fun t => dist (α t) (β t)) (Icc a b) := by
  let D (t : ℝ) := ‖α t-β t‖^2
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt D (2*inner ℝ (α t-β t) (f t (α t)-f t (β t))) (Icc a b) t := by
    simpa only [D,Pi.sub_apply] using ((hα t ht).sub (hβ t ht)).norm_sq
  have hAt (t : ℝ) (ht : t ∈ Ioo a b) := (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hM : MonotoneOn D (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (hd t ht).continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hAt t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hAt t ht).deriv,real_inner_comm]
      exact mul_nonneg (by norm_num) (hmono t (Ioo_subset_Icc_self ht) (α t) (β t))
  intro s hs t ht hst
  change dist (α s) (β s) ≤ dist (α t) (β t)
  rw [dist_eq_norm,dist_eq_norm]
  apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
  simpa only [D,pow_two] using hM hs ht hst

section Global
variable [CompleteSpace E]

omit [CompleteSpace E] in
private theorem forward_eq {f : ℝ → E → E} {a b : ℝ} {K : ℝ≥0}
    (hL : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    {α β : ℝ → E}
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t)
    (hβ : ∀ t ∈ Icc a b, HasDerivWithinAt β (f t (β t)) (Icc a b) t)
    (hinit : α a = β a) : Set.EqOn α β (Icc a b) :=
  ODE_solution_unique_of_mem_Icc_right (s := fun _ => Set.univ)
    (fun t ht => (hL t (Ico_subset_Icc_self ht)).lipschitzOnWith)
    (fun t ht => (hα t ht).continuousWithinAt)
    (fun t ht => (hα t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => mem_univ _)
    (fun t ht => (hβ t ht).continuousWithinAt)
    (fun t ht => (hβ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => mem_univ _) hinit

theorem compact_monotone_flow (f : ℝ → E → E) {b : ℝ} (hb : 0 < b)
    (K B : ℝ≥0) (hL : ∀ t ∈ Icc 0 b, LipschitzWith K (f t))
    (hC : ∀ y, ContinuousOn (fun t => f t y) (Icc 0 b))
    (hB : ∀ t ∈ Icc 0 b, ‖f t 0‖ ≤ B)
    (hmon : ∀ t ∈ Icc 0 b, ∀ x y, 0 ≤ inner ℝ (f t x-f t y) (x-y)) :
    ∃ T : ℝ → E ≃ E, T 0 = Equiv.refl E ∧
      (∀ t ∈ Icc 0 b, LipschitzWith 1 (T t).symm) ∧
      (∀ t ∈ Icc 0 b, LipschitzWith ⟨Real.exp (K*t), (Real.exp_pos _).le⟩ (T t)) ∧
      (∀ y t, t ∈ Icc 0 b →
        HasDerivWithinAt (fun s => T s y) (f t (T t y)) (Icc 0 b) t) := by
  classical
  choose α hα₀ hα using ode_on_compact_right f hb K B hL hC hB
  have hT (t : ℝ) (ht : t ∈ Ioc 0 b) :=
    compact_flow_bilipschitz f ht.1 K B
      (fun s hs => hL s (Icc_subset_Icc_right ht.2 hs))
      (fun y => (hC y).mono (Icc_subset_Icc_right ht.2))
      (fun s hs => hB s (Icc_subset_Icc_right ht.2 hs))
  let T (t : ℝ) : E ≃ E := if ht : t ∈ Ioc 0 b then Classical.choose (hT t ht) else Equiv.refl E
  have T0 : T 0 = Equiv.refl E := by simp [T]
  have hp (t : ℝ) (ht : t ∈ Ioc 0 b) :
      (∀ y, ∃ γ : ℝ → E, γ 0 = y ∧ γ t = T t y ∧
        ∀ s ∈ Icc 0 t, HasDerivWithinAt γ (f s (γ s)) (Icc 0 t) s) ∧
      LipschitzWith ⟨Real.exp (K*t), (Real.exp_pos _).le⟩ (T t) := by
    have H := Classical.choose_spec (hT t ht)
    simpa only [T,dite_eq_left ht,sub_zero] using And.intro H.2.2 H.1
  have hmatch (t : ℝ) (ht : t ∈ Icc 0 b) (y : E) : T t y = α y t := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [T0,Equiv.refl_apply,hα₀]
    obtain ⟨γ,hγ₀,hγt,hγ⟩ := (hp t ⟨ht0,ht.2⟩).1 y
    have hs : Icc (0:ℝ) t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
    have heq := forward_eq (fun s hs' => hL s (hs hs')) hγ
      (fun s hh => (hα y s (hs hh)).mono hs) (hγ₀.trans (hα₀ y).symm)
    exact hγt.symm.trans (heq (right_mem_Icc.mpr ht0.le))
  refine ⟨T,T0,fun t ht => ?_,fun t ht => ?_,fun y t ht => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun z w => ?_
    have h := monotone_field_expands f hmon (hα ((T t).symm z)) (hα ((T t).symm w))
      (left_mem_Icc.mpr hb.le) ht ht.1
    change dist (α ((T t).symm z) 0) (α ((T t).symm w) 0) ≤
      dist (α ((T t).symm z) t) (α ((T t).symm w) t) at h
    rw [hα₀,hα₀,← hmatch t ht,← hmatch t ht,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
    simpa only [NNReal.coe_one,one_mul] using h
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have he : (⟨Real.exp ((K:ℝ)*0), (Real.exp_pos _).le⟩ : ℝ≥0) = 1 := by
        apply Subtype.ext
        simp
      rw [he,T0]
      exact LipschitzWith.id
    exact (hp t ⟨ht0,ht.2⟩).2
  · rw [hmatch t ht]
    exact (hα y t ht).congr_of_mem (fun s hs => hmatch s hs y) ht

end Global

section Actual
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The actual trajectory family T_τ solving x' = −½ ∇log ρ_τ,
with the manuscript's contractive inverse. -/
theorem actual_heat_probability_flow {U : E → ℝ} (hU : ContDiff ℝ 1 U)
    (hconv : ConvexOn ℝ (univ : Set E) U) {L : ℝ≥0}
    (hLip : LipschitzWith L (fderiv ℝ U))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {b : ℝ} (hb : 0 < b) :
    ∃ T : ℝ → E ≃ E, T 0 = Equiv.refl E ∧
      (∀ t ∈ Icc 0 b, LipschitzWith 1 (T t).symm) ∧
      (∀ t ∈ Icc 0 b, LipschitzWith ⟨Real.exp ((L:ℝ)/2*t), (Real.exp_pos _).le⟩ (T t)) ∧
      (∀ y t, t ∈ Icc 0 b →
        HasDerivWithinAt (fun s => T s y) (heatVelocity U t (T t y)) (Icc 0 b) t) := by
  have hC (y : E) : ContinuousOn (fun t => heatVelocity U t y) (Icc 0 b) :=
    (heatVelocity_time_continuousOn hU.differentiable_one hconv hLip hi y).mono Icc_subset_Ici_self
  obtain ⟨t₀,ht₀,hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0,left_mem_Icc.mpr hb.le⟩ (hC 0).norm
  let B : ℝ≥0 := ‖heatVelocity U t₀ 0‖₊
  have hB : ∀ t ∈ Icc 0 b, ‖heatVelocity U t 0‖ ≤ B := isMaxOn_iff.mp hmax
  exact compact_monotone_flow (heatVelocity U) hb (L/2) B
    (fun t _ => heatVelocity_spatial_lipschitz hU hconv hLip hi t) hC hB
    (fun t _ => heatVelocity_monotone hU hconv hLip hi t)

end Actual
end
end ColdStartV13.HeatProbabilityFlow

#assert_standard_axioms ColdStartV13.HeatProbabilityFlow.actual_heat_probability_flow
#print axioms ColdStartV13.HeatProbabilityFlow.actual_heat_probability_flow
