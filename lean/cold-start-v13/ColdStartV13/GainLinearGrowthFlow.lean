import ColdStartV13.GainSmoothCutoff

/-! Actual autonomous C¹ flows for linear-growth fields. -/

open Set Filter Metric
open scoped Topology NNReal

namespace ColdStartV13.GainLinearGrowthFlow

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local instance : CompleteSpace W := FiniteDimensional.complete ℝ W
private local instance : NormedAddCommGroup (W→L[ℝ]W) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (W→L[ℝ]W) := ContinuousLinearMap.toNormedSpace

open private trajectories_eq reverseTime reverse_trajectory from ColdStartV13.GainGlobal

/-- Compactly smooth truncation which never increases the field norm. -/
theorem smooth_truncate (v : W→W) (hv : ContDiff ℝ 1 v) {R : ℝ} (hR : 0 < R) :
    ∃ g : W→W, ∃ K : ℝ≥0, ContDiff ℝ 1 g ∧ LipschitzWith K g ∧
      (∀ z, ‖g z‖ ≤ ‖v z‖) ∧ ∀ z, ‖z‖ ≤ R → g z = v z := by
  let χ : ContDiffBump (0:W) := ⟨R,R+1,hR,by linarith⟩
  let g := fun z => χ z • v z
  have hg : ContDiff ℝ 1 g := χ.contDiff.smul hv
  have hgs : HasCompactSupport g := χ.hasCompactSupport.smul_right
  obtain ⟨B,hB⟩ := (hg.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
    (hgs.fderiv ℝ).norm
  let K : ℝ≥0 := ⟨max 0 B,le_max_left ..⟩
  have hK : LipschitzWith K g :=
    lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable one_ne_zero)
      (fun z => (hB (mem_range_self z)).trans (le_max_right ..))
  refine ⟨g,K,hg,hK,fun z => ?_,fun z hz => ?_⟩
  · rw [show g z = χ z • v z from rfl,norm_smul,Real.norm_of_nonneg χ.nonneg]
    exact (mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg _)).trans_eq (one_mul _)
  · rw [show g z = χ z • v z from rfl,χ.one_of_mem_closedBall (by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hz),one_smul]

omit [FiniteDimensional ℝ W] in
/-- Uniform compact-time norm bound for every solution, independent of
local Lipschitz constants and of any truncation used to obtain it. -/
theorem linear_growth_trajectory_bound (v : W→W) (C B : ℝ≥0)
    (hB : ∀ z, ‖v z‖ ≤ (C:ℝ)*‖z‖+B) {a b : ℝ}
    (α : ℝ→W) {m : ℝ} (hα₀ : ‖α a‖ ≤ m)
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (v (α t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, ‖α t‖ ≤ gronwallBound m C B (b-a) := by
  have hm : 0 ≤ m := (norm_nonneg _).trans hα₀
  have hCont : ContinuousOn α (Icc a b) := fun t ht => (hα t ht).continuousWithinAt
  have hRight (t : ℝ) (ht : t ∈ Ico a b) : HasDerivWithinAt α (v (α t)) (Ici t) t :=
    (hα t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (K:=(C:ℝ)) (ε:=(B:ℝ)) hCont hRight
    hα₀ (fun t _ => hB (α t))
  exact fun t ht => (h t ht).trans
    (gronwallBound_mono hm B.coe_nonneg C.coe_nonneg (sub_le_sub_right ht.2 a))

theorem autonomous_linear_growth_exists (v : W→W) (hv : ContDiff ℝ 1 v) (C B : ℝ≥0)
    (hB : ∀ z, ‖v z‖ ≤ (C:ℝ)*‖z‖+B) {a b : ℝ} (hab : a < b) (x : W) :
    ∃ α : ℝ→W, α a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt α (v (α t)) (Icc a b) t := by
  let R := max 1 (gronwallBound ‖x‖ C B (b-a))
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨g,L,hg,hL,hN,hEq⟩ := smooth_truncate v hv hR
  obtain ⟨α,hα₀,hα⟩ := ColdStartV13.GainGlobal.ode_on_compact_right (fun _ => g) hab L
    ‖g 0‖₊ (fun _ _ => hL) (fun _ => continuousOn_const) (fun _ _ => le_rfl) x
  have h := linear_growth_trajectory_bound g C B (fun z => (hN z).trans (hB z)) α
    (by rw [hα₀]) hα
  refine ⟨α,hα₀,fun t ht => ?_⟩
  have heq := hEq (α t) ((h t ht).trans (le_max_right ..))
  simpa only [heq] using hα t ht

theorem autonomous_unique (v : W→W) (hv : ContDiff ℝ 1 v) {a b : ℝ} (hab : a ≤ b)
    {α β : ℝ→W}
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (v (α t)) (Icc a b) t)
    (hβ : ∀ t ∈ Icc a b, HasDerivWithinAt β (v (β t)) (Icc a b) t)
    (h₀ : α a = β a) :
    EqOn α β (Icc a b) := by
  have ht : (Icc a b).Nonempty := ⟨a,left_mem_Icc.mpr hab⟩
  obtain ⟨ta,_,ha⟩ := isCompact_Icc.exists_isMaxOn ht
    (fun t ht => ((hα t ht).continuousWithinAt.norm) :
      ContinuousOn (fun t => ‖α t‖) (Icc a b))
  obtain ⟨tb,_,hb⟩ := isCompact_Icc.exists_isMaxOn ht
    (fun t ht => ((hβ t ht).continuousWithinAt.norm) :
      ContinuousOn (fun t => ‖β t‖) (Icc a b))
  let R := max 1 (max ‖α ta‖ ‖β tb‖)
  obtain ⟨g,L,_,hL,_,hEq⟩ := smooth_truncate v hv (show 0 < R from zero_lt_one.trans_le (le_max_left ..))
  have hαg (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt α (g (α t)) (Icc a b) t := by
    rw [hEq (α t) ((ha ht).trans ((le_max_left ..).trans (le_max_right ..)))]
    exact hα t ht
  have hβg (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt β (g (β t)) (Icc a b) t := by
    rw [hEq (β t) ((hb ht).trans ((le_max_right ..).trans (le_max_right ..)))]
    exact hβ t ht
  exact trajectories_eq (f:=fun _ => g) (fun _ _ => hL) hαg hβg h₀

set_option maxHeartbeats 800000 in
/-- A linear-growth autonomous C¹ vector field has genuine global
forward/backward characteristics on each compact interval. The
forward and backward families are jointly C¹ on the interior. -/
theorem autonomous_linear_growth_characteristics (v : W→W) (hv : ContDiff ℝ 1 v)
    (C B : ℝ≥0) (hB : ∀ z, ‖v z‖ ≤ (C:ℝ)*‖z‖+B)
    {a b : ℝ} (hab : a < b) :
    ∃ e : ℝ→W≃W, (∀ z, e a z = z) ∧
      (∀ z t, t ∈ Icc a b → HasDerivWithinAt (fun s => e s z) (v (e t z)) (Icc a b) t) ∧
      ContDiffOn ℝ 1 (fun p : ℝ×W => e p.1 p.2) (Ioo a b ×ˢ Set.univ) ∧
      ContDiffOn ℝ 1 (fun p : ℝ×W => (e p.1).symm p.2) (Ioo a b ×ˢ Set.univ) := by
  choose α hα₀ hα using autonomous_linear_growth_exists v hv C B hB hab
  have hPhi (t : ℝ) (ht : t ∈ Icc a b) : ∃ e : W≃W, ∀ z, e z = α z t := by
    by_cases he : t = a
    · subst t
      exact ⟨Equiv.refl W,fun z => (hα₀ z).symm⟩
    have hat : a < t := lt_of_le_of_ne ht.1 (Ne.symm he)
    let anti := fun w => -v w
    have hAnti : ContDiff ℝ 1 anti := hv.neg
    have hAntiB (w : W) : ‖anti w‖ ≤ (C:ℝ)*‖w‖+B := by simpa [anti] using hB w
    choose β hβ₀ hβ using autonomous_linear_growth_exists anti hAnti C B hAntiB hat
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    let rev := reverseTime a t
    have hr₁ : rev a = t := by dsimp [rev,reverseTime]; ring
    have hr₂ : rev t = a := by dsimp [rev,reverseTime]; ring
    have hinvL (y : W) : β (α y t) t = y := by
      have hrev (u : ℝ) (hu : u ∈ Icc a t) :
          HasDerivWithinAt (α y ∘ rev) (anti ((α y ∘ rev) u)) (Icc a t) u :=
        reverse_trajectory (fun _ => v) (α y) (fun q hq => (hα y q (hsub hq)).mono hsub) u hu
      have hinit : β (α y t) a = (α y ∘ rev) a := by rw [hβ₀,Function.comp_apply,hr₁]
      have h := autonomous_unique anti hAnti hat.le (hβ (α y t)) hrev hinit (right_mem_Icc.mpr hat.le)
      rw [Function.comp_apply,hr₂,hα₀] at h
      exact h
    have hinvR (y : W) : α (β y t) t = y := by
      have hrev (u : ℝ) (hu : u ∈ Icc a t) :
          HasDerivWithinAt (β y ∘ rev) (v ((β y ∘ rev) u)) (Icc a t) u := by
        have h := reverse_trajectory (fun _ => anti) (β y) (hβ y) u hu
        simpa only [anti,neg_neg,Function.comp_apply] using h
      have hinit : α (β y t) a = (β y ∘ rev) a := by rw [hα₀,Function.comp_apply,hr₁]
      have h := autonomous_unique v hv hat.le (fun u hu => (hα _ u (hsub hu)).mono hsub)
        hrev hinit (right_mem_Icc.mpr hat.le)
      rw [Function.comp_apply,hr₂,hβ₀] at h
      exact h
    exact ⟨⟨(fun z => α z t),(fun z => β z t),hinvL,hinvR⟩,fun _ => rfl⟩
  choose Φ hΦ using hPhi
  classical
  let e := fun t => if ht : t ∈ Icc a b then Φ t ht else Equiv.refl W
  have hEq (t : ℝ) (ht : t ∈ Icc a b) (z : W) : e t z = α z t := by
    simp only [e,dite_eq_left ht,hΦ]
  have heA (z : W) : e a z = z := (hEq a (left_mem_Icc.mpr hab.le) z).trans (hα₀ z)
  have heODE (z : W) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => e s z) (v (e t z)) (Icc a b) t := by
    rw [hEq t ht]
    exact (hα z t ht).congr (fun s hs => hEq s hs z) (hEq t ht z)
  have hLocal (x : W) :
      ∃ β : W→ℝ→W, (∀ y ∈ ball x 1, ∀ t ∈ Icc a b, α y t = β y t) ∧
        ContDiffOn ℝ 1 (fun p : ℝ×W => β p.2 p.1) (Ioo a b ×ˢ Set.univ) ∧
        ∀ t ∈ Icc a b, ∀ y, ∃ J : W→L[ℝ]W,
          HasFDerivAt (fun z => β z t) J y ∧ Function.Injective J := by
    let R := max 1 (gronwallBound (‖x‖+1) C B (b-a))
    have hR : 0 < R := zero_lt_one.trans_le (le_max_left ..)
    obtain ⟨g,K,hg,hK,_,hTrunc⟩ := smooth_truncate v hv hR
    choose β hβ₀ hβ using ColdStartV13.GainGlobal.ode_on_compact_right (fun _ => g) hab K
      ‖g 0‖₊ (fun _ _ => hK) (fun _ => continuousOn_const) (fun _ _ => le_rfl)
    have hD : ∀ t ∈ Icc a b, ∀ y, HasFDerivAt g (fderiv ℝ g y) y :=
      fun _ _ y => (hg.differentiable one_ne_zero y).hasFDerivAt
    have hDc (t : ℝ) (_ : t ∈ Icc a b) (z : W) :
        ContinuousAt (fun p : ℝ×W => fderiv ℝ g p.2) (t,z) :=
      ((hg.continuous_fderiv one_ne_zero).comp continuous_snd).continuousAt
    obtain ⟨J,hJ₀,hJ,_,hJD,hBC⟩ := ColdStartV13.GainFlowJoint.flow_joint_contDiffOn hab
      (fun _ => g) K (fun _ _ => hK) (hg.continuous.comp continuous_snd).continuousOn
      (fun p => fderiv ℝ g p.2) hD hDc β hβ₀ hβ
    refine ⟨β,fun y hy t ht => ?_,hBC,fun t ht y => ?_⟩
    · have hny : ‖y‖ ≤ ‖x‖+1 := by
        have hi := norm_le_norm_sub_add y x
        have hh : ‖y-x‖ < 1 := by simpa only [mem_ball,dist_eq_norm] using hy
        linarith
      have hB' := linear_growth_trajectory_bound v C B hB (α y)
        (show ‖α y a‖ ≤ ‖x‖+1 by rw [hα₀]; exact hny) (hα y)
      have hαg (u : ℝ) (hu : u ∈ Icc a b) :
          HasDerivWithinAt (α y) (g (α y u)) (Icc a b) u := by
        rw [hTrunc (α y u) ((hB' u hu).trans (le_max_right ..))]
        exact hα y u hu
      exact trajectories_eq (f:=fun _ => g) (fun _ _ => hK) hαg (hβ y)
        ((hα₀ y).trans (hβ₀ y).symm) ht
    · refine ⟨J y t,hJD t ht y,?_⟩
      exact ColdStartV13.GainBackward.linear_variation_injective
        (fun s => fderiv ℝ g (β y s)) (J y)
        (fun s _ => norm_fderiv_le_of_lipschitz ℝ hK) (hJ₀ y) (hJ y) t ht
  have heC : ContDiffOn ℝ 1 (fun p : ℝ×W => e p.1 p.2) (Ioo a b ×ˢ Set.univ) := by
    intro p hp
    obtain ⟨β,hβ,hBC,_⟩ := hLocal p.2
    let U := Ioo a b ×ˢ ball p.2 1
    have hU : IsOpen U := isOpen_Ioo.prod isOpen_ball
    have hpU : p ∈ U := ⟨hp.1,mem_ball_self one_pos⟩
    have hh := (hBC p hp).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
    refine (hh.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hU.mem_nhds hpU] with q hq
    have ht : q.1 ∈ Icc a b := Ioo_subset_Icc_self hq.1
    exact (hEq q.1 ht q.2).trans (hβ q.2 hq.2 q.1 ht)
  have hND (t : ℝ) (ht : t ∈ Ioo a b) (z : W) :
      ∃ J : W→L[ℝ]W, HasFDerivAt (e t) J z ∧ Function.Injective J := by
    obtain ⟨β,hβ,_,hJ⟩ := hLocal z
    have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
    obtain ⟨J,hJd,hJi⟩ := hJ t ht' z
    refine ⟨J,hJd.congr_of_eventuallyEq ?_,hJi⟩
    filter_upwards [ball_mem_nhds z one_pos] with y hy
    exact (hEq t ht' y).trans (hβ y hy t ht')
  exact ⟨e,heA,heODE,heC,ColdStartV13.GainBackward.inverse_family_contDiffOn
    (Ioo a b) isOpen_Ioo e heC hND⟩

end
end ColdStartV13.GainLinearGrowthFlow
