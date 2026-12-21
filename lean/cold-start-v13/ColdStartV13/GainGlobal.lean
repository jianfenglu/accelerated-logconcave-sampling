import ColdStartV13.GainFlow

/-!
# Continuation of the gain ODE on compact interior time intervals

A bounded radial truncation permits use of the bounded-field Picard theorem.
Grönwall puts the resulting trajectory inside the truncation radius, so it
solves the original equation. This is a pathwise statement, not an
identification of the transport's pushforward law.
-/

open Set Metric
open scoped NNReal Topology

namespace ColdStartV13.GainGlobal

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private def clip (R : ℝ) (z : W) : W := (R / max R ‖z‖) • z

private theorem clip_norm_le (R : ℝ) (hR : 0 < R) (z : W) :
    ‖clip R z‖ ≤ min R ‖z‖ := by
  have hm : 0 < max R ‖z‖ := hR.trans_le (le_max_left ..)
  unfold clip
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hm.le), le_min_iff]
  exact ⟨(div_mul_eq_mul_div ..).trans_le ((div_le_iff₀ hm).mpr
      (mul_le_mul_of_nonneg_left (le_max_right ..) hR.le)),
    (mul_le_mul_of_nonneg_right ((div_le_one hm).mpr (le_max_left ..)) (norm_nonneg _)).trans_eq
      (one_mul _)⟩

private theorem clip_eq (R : ℝ) (hR : 0 < R) (z : W) (hz : ‖z‖ ≤ R) :
    clip R z = z := by
  simp [clip,max_eq_left hz,hR.ne']

private theorem clip_lipschitz (R : ℝ) (hR : 0 < R) :
    LipschitzWith 2 (clip (W:=W) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  let mx := max R ‖x‖
  let my := max R ‖y‖
  have hx : 0 < mx := hR.trans_le (le_max_left ..)
  have hy : 0 < my := hR.trans_le (le_max_left ..)
  have hRx : R ≤ mx := le_max_left ..
  have hRy : ‖y‖ ≤ my := le_max_right ..
  have hd : |mx-my| ≤ ‖x-y‖ := by
    dsimp [mx,my]
    exact ((abs_max_sub_max_le_max R ‖x‖ R ‖y‖).trans_eq (by simp)).trans
      (abs_norm_sub_norm_le _ _)
  have hs : ‖(R/mx) • (x-y)‖ ≤ ‖x-y‖ := by
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg hR.le hx.le)]
    exact (mul_le_mul_of_nonneg_right ((div_le_one hx).mpr hRx) (norm_nonneg _)).trans_eq
      (one_mul _)
  have he : R/mx-R/my = (my-mx)*(R/mx)/my := by
    field_simp [hx.ne',hy.ne']
  have hm : ‖(R/mx-R/my) • y‖ ≤ |mx-my| := by
    rw [norm_smul, he, norm_div, norm_mul, Real.norm_of_nonneg hy.le,
      Real.norm_of_nonneg (div_nonneg hR.le hx.le), Real.norm_eq_abs, abs_sub_comm my mx]
    rw [div_mul_eq_mul_div, div_le_iff₀ hy]
    calc
      |mx-my| * (R/mx)*‖y‖ ≤ |mx-my| * (R/mx)*my :=
        mul_le_mul_of_nonneg_left hRy (by positivity)
      _ ≤ |mx-my| * my := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((div_le_one hx).mpr hRx) (abs_nonneg (mx-my))) hy.le
  change ‖(R/mx) • x-(R/my) • y‖ ≤ _
  rw [show (R/mx) • x-(R/my) • y =
    (R/mx) • (x-y)+(R/mx-R/my) • y by rw [smul_sub,sub_smul]; abel]
  have h := (norm_add_le _ _).trans (add_le_add hs (hm.trans hd))
  exact h.trans_eq (by norm_num; ring)

variable [CompleteSpace W]

/-- Compact-interval ODE existence for spatially globally Lipschitz fields.
The field itself need not be bounded in space. The time bound need only hold
at the origin. -/
theorem ode_on_compact_right (f : ℝ → W → W) {a b : ℝ} (hab : a < b)
    (K B : ℝ≥0)
    (hL : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hC : ∀ y, ContinuousOn (fun t => f t y) (Icc a b))
    (hB : ∀ t ∈ Icc a b, ‖f t 0‖ ≤ B) (y : W) :
    ∃ α : ℝ → W, α a = y ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t) := by
  have hlin (t : ℝ) (ht : t ∈ Icc a b) (z : W) : ‖f t z‖ ≤ (K:ℝ)*‖z‖+(B:ℝ) := by
    have h := (hL t ht).dist_le_mul z 0
    simp only [dist_eq_norm,sub_zero] at h
    exact (norm_le_norm_sub_add (f t z) (f t 0)).trans (add_le_add h (hB t ht))
  let R := gronwallBound ‖y‖ K B (b-a)+1
  have hbound : ‖y‖ ≤ gronwallBound ‖y‖ K B (b-a) := by
    simpa only [gronwallBound_x0] using
      gronwallBound_mono (norm_nonneg y) B.coe_nonneg K.coe_nonneg (sub_nonneg.mpr hab.le)
  have hR : 0 < R := by dsimp [R]; linarith [norm_nonneg y]
  let F : ℝ → W → W := fun t z => f t (clip R z)
  let L : ℝ≥0 := K*⟨R,hR.le⟩+B
  have hFL (t : ℝ) (ht : t ∈ Icc a b) : LipschitzWith (K*2) (F t) :=
    (hL t ht).comp (clip_lipschitz R hR)
  have hFC (z : W) : ContinuousOn (fun t => F t z) (Icc a b) := hC (clip R z)
  have hnorm (t : ℝ) (ht : t ∈ Icc a b) (z : W) : ‖F t z‖ ≤ L := by
    change ‖F t z‖ ≤ (K:ℝ)*R+(B:ℝ)
    exact (hlin t ht _).trans (add_le_add (mul_le_mul_of_nonneg_left
      ((clip_norm_le R hR z).trans (min_le_left ..)) K.coe_nonneg) le_rfl)
  let aI : Icc a b := ⟨a,left_mem_Icc.mpr hab.le⟩
  let D : ℝ≥0 := ⟨(L:ℝ)*(b-a),mul_nonneg L.coe_nonneg (sub_nonneg.mpr hab.le)⟩
  have hpl : IsPicardLindelof F aI y D 0 L (K*2) := by
    constructor
    · exact fun t ht => (hFL t ht).lipschitzOnWith
    · exact fun z _ => hFC z
    · exact fun t ht z _ => hnorm t ht z
    · change (L:ℝ) * max (b-a) (a-a) ≤ (L:ℝ)*(b-a) - 0
      rw [sub_self,sub_zero,max_eq_left (sub_nonneg.mpr hab.le)]
  obtain ⟨α,hα₀,hα⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hαc : ContinuousOn α (Icc a b) := fun t ht => (hα t ht).continuousWithinAt
  have hright (t : ℝ) (ht : t ∈ Ico a b) : HasDerivWithinAt α (F t (α t)) (Ici t) t := by
    exact (hα t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨ht.1,ht.2⟩)
  have hαbound := norm_le_gronwallBound_of_norm_deriv_right_le (K:=(K:ℝ)) (ε:=(B:ℝ)) hαc hright
    (show ‖α a‖ ≤ ‖y‖ by rw [show α a = y from hα₀])
    (fun t ht => (hlin t (Ico_subset_Icc_self ht) _).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        ((clip_norm_le R hR (α t)).trans (min_le_right ..)) K.coe_nonneg) le_rfl))
  refine ⟨α,hα₀,fun t ht => ?_⟩
  have hz : ‖α t‖ ≤ R := by
    have h := (hαbound t ht).trans
      (gronwallBound_mono (norm_nonneg y) B.coe_nonneg K.coe_nonneg (sub_le_sub_right ht.2 a))
    dsimp [R]
    linarith
  simpa only [F,clip_eq R hR (α t) hz] using hα t ht

private def reverseTime (a b t : ℝ) : ℝ := a+b-t

private theorem reverseTime_mem {a b t : ℝ} (ht : t ∈ Icc a b) :
    reverseTime a b t ∈ Icc a b := by
  have h₁ := ht.1
  have h₂ := ht.2
  constructor <;> dsimp [reverseTime] <;> linarith

omit [CompleteSpace W] in
private theorem reverse_trajectory {a b : ℝ} (f : ℝ → W → W) (α : ℝ → W)
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (α ∘ reverseTime a b)
      (-(f (reverseTime a b t) (α (reverseTime a b t)))) (Icc a b) t := by
  intro t ht
  have hd : HasDerivAt (reverseTime a b) (-1:ℝ) t := (hasDerivAt_id t).const_sub (a+b)
  have h := (hα _ (reverseTime_mem ht)).scomp t hd.hasDerivWithinAt
    (show Set.MapsTo (reverseTime a b) (Icc a b) (Icc a b) from fun _ => reverseTime_mem)
  simpa only [neg_smul,one_smul] using h

omit [CompleteSpace W] in
private theorem trajectories_gronwall {a b : ℝ} {f : ℝ → W → W} {K : ℝ≥0}
    (hL : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    {α β : ℝ → W}
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t)
    (hβ : ∀ t ∈ Icc a b, HasDerivWithinAt β (f t (β t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, dist (α t) (β t) ≤ dist (α a) (β a) * Real.exp (K*(t-a)) :=
  dist_le_of_trajectories_ODE_of_mem (s:=fun _ => Set.univ)
    (fun t ht => (hL t (Ico_subset_Icc_self ht)).lipschitzOnWith)
    (fun t ht => (hα t ht).continuousWithinAt)
    (fun t ht => (hα t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun _ _ => Set.mem_univ _)
    (fun t ht => (hβ t ht).continuousWithinAt)
    (fun t ht => (hβ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun _ _ => Set.mem_univ _) le_rfl

omit [CompleteSpace W] in
private theorem trajectories_eq {a b : ℝ} {f : ℝ → W → W} {K : ℝ≥0}
    (hL : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    {α β : ℝ → W}
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t)
    (hβ : ∀ t ∈ Icc a b, HasDerivWithinAt β (f t (β t)) (Icc a b) t)
    (heq : α a = β a) : Set.EqOn α β (Icc a b) := by
  intro t ht
  have h := trajectories_gronwall hL hα hβ t ht
  rw [heq,dist_self,zero_mul,dist_le_zero] at h
  exact h

/-- Endpoints of the continuous compact-time ODE determine a bijection of the
whole spatial space; forward and inverse are exponentially Lipschitz. -/
theorem compact_flow_bilipschitz (f : ℝ → W → W) {a b : ℝ} (hab : a < b)
    (K B : ℝ≥0)
    (hL : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hC : ∀ y, ContinuousOn (fun t => f t y) (Icc a b))
    (hB : ∀ t ∈ Icc a b, ‖f t 0‖ ≤ B) :
    ∃ Φ : W ≃ W,
      let M : ℝ≥0 := ⟨Real.exp (K*(b-a)), (Real.exp_pos _).le⟩
      LipschitzWith M Φ ∧ LipschitzWith M Φ.symm ∧
      ∀ y, ∃ α : ℝ → W, α a = y ∧ α b = Φ y ∧
        ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t := by
  let rev := reverseTime a b
  have hr₁ : rev a = b := by dsimp [rev,reverseTime]; ring
  have hr₂ : rev b = a := by dsimp [rev,reverseTime]; ring
  let F : ℝ → W → W := fun t z => -f (rev t) z
  have hRL (t : ℝ) (ht : t ∈ Icc a b) : LipschitzWith K (F t) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    change dist (-f (rev t) z) (-f (rev t) w) ≤ _
    rw [dist_neg_neg]
    exact (hL _ (reverseTime_mem ht)).dist_le_mul z w
  have hRC (z : W) : ContinuousOn (fun t => F t z) (Icc a b) :=
    ((hC z).comp (by change ContinuousOn (fun t : ℝ => a+b-t) _; fun_prop)
      (fun _ => reverseTime_mem)).neg
  have hRB (t : ℝ) (ht : t ∈ Icc a b) : ‖F t 0‖ ≤ B := by
    change ‖-f (rev t) 0‖ ≤ _
    rw [norm_neg]
    exact hB _ (reverseTime_mem ht)
  choose α hα₀ hα using ode_on_compact_right f hab K B hL hC hB
  choose β hβ₀ hβ using ode_on_compact_right F hab K B hRL hRC hRB
  have hinvL (y : W) : β (α y b) b = y := by
    have hrev (t : ℝ) (ht : t ∈ Icc a b) :
        HasDerivWithinAt (α y ∘ rev) (F t ((α y ∘ rev) t)) (Icc a b) t :=
      reverse_trajectory f (α y) (hα y) t ht
    have hinit : β (α y b) a = (α y ∘ rev) a := by rw [hβ₀,Function.comp_apply,hr₁]
    have h := trajectories_eq hRL (hβ (α y b)) hrev hinit (right_mem_Icc.mpr hab.le)
    rw [Function.comp_apply,hr₂,hα₀] at h
    exact h
  have hinvR (y : W) : α (β y b) b = y := by
    have hrev (t : ℝ) (ht : t ∈ Icc a b) :
        HasDerivWithinAt (β y ∘ rev) (f t ((β y ∘ rev) t)) (Icc a b) t := by
      have h := reverse_trajectory F (β y) (hβ y) t ht
      change HasDerivWithinAt (β y ∘ rev) (-(-f (rev (rev t)) (β y (rev t)))) (Icc a b) t at h
      have he : rev (rev t) = t := by dsimp [rev,reverseTime]; ring
      simpa only [neg_neg,he,Function.comp_apply] using h
    have hinit : α (β y b) a = (β y ∘ rev) a := by rw [hα₀,Function.comp_apply,hr₁]
    have h := trajectories_eq hL (hα (β y b)) hrev hinit (right_mem_Icc.mpr hab.le)
    rw [Function.comp_apply,hr₂,hβ₀] at h
    exact h
  let Φ : W ≃ W := ⟨fun y => α y b,fun y => β y b,hinvL,hinvR⟩
  refine ⟨Φ, LipschitzWith.of_dist_le_mul (fun y z => ?_),
    LipschitzWith.of_dist_le_mul (fun y z => ?_),fun y => ⟨α y,hα₀ y,rfl,hα y⟩⟩
  · have h := trajectories_gronwall hL (hα y) (hα z) b (right_mem_Icc.mpr hab.le)
    rw [hα₀,hα₀] at h
    exact h.trans_eq (mul_comm ..)
  · have h := trajectories_gronwall hRL (hβ y) (hβ z) b (right_mem_Icc.mpr hab.le)
    rw [hβ₀,hβ₀] at h
    exact h.trans_eq (mul_comm ..)

section Posterior

open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GainPath ColdStartV13.ForceContinuity
open ColdStartV13.GainFieldLipschitz ColdStartV13.GainFlow ColdStartV13.GaussianConvolution
open ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The true two-row force field admits a bi-Lipschitz endpoint flow on
every compact interval of a C¹ path contained in the open gain disk.
This API proves pathwise ODE existence and invertibility, separate from
the evolving observation law. -/
theorem v13_gain_compact_flow {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (x : E)
    (G : ℝ → Gain) (hG : ContDiff ℝ 1 G) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hgain : ∀ t ∈ Icc t₀ t₁, G t ∈ disk) :
    let F := scaledPotential U a
    let μ := gibbs F
    let v := actualVelocity μ F r x G
    ∃ M : ℝ≥0, ∃ Φ : (E×E) ≃ (E×E),
      LipschitzWith M Φ ∧ LipschitzWith M Φ.symm ∧
      ∀ y, ∃ α : ℝ → E×E, α t₀ = y ∧ α t₁ = Φ y ∧
        ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt α (v t (α t)) (Icc t₀ t₁) t := by
  intro F μ v
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  have hF : LipschitzWith a₀ (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip a₀
  have hCt (y : E×E) : ContinuousOn (fun t => v t y) (Icc t₀ t₁) := by
    intro t ht'
    let j : ℝ → ℝ×(E×E) := fun s => (s,y)
    have hj : ContinuousAt j t := (continuous_id.prodMk continuous_const).continuousAt
    have hv : ContinuousAt (Function.uncurry v) (j t) :=
      gainField_continuousAt μ hF hr x G hG (t,y) (hgain t ht')
    exact (hv.comp hj).continuousWithinAt
  have hD : Continuous (deriv G) := by
    have hf := (contDiff_one_iff_fderiv.mp hG).2
    simpa only [fderiv_apply_one_eq_deriv] using hf.clm_apply (continuous_const (y := (1:ℝ)))
  have hne : (Icc t₀ t₁).Nonempty := ⟨t₀,left_mem_Icc.mpr ht.le⟩
  obtain ⟨td,_,hd⟩ := isCompact_Icc.exists_isMaxOn hne hD.nnnorm.continuousOn
  obtain ⟨tb,_,hb⟩ := isCompact_Icc.exists_isMaxOn hne (hCt 0).nnnorm
  let K : ℝ≥0 := 2*‖r‖₊^2*a₀*‖deriv G td‖₊
  have hL (t : ℝ) (ht' : t ∈ Icc t₀ t₁) : LipschitzWith K (v t) :=
    (v13_gainField_space_uniform hk ha hr hr1 hU hsc hLip x₀ hmode x (hgain t ht')
      (deriv G t)).weaken (mul_le_mul_of_nonneg_left (hd ht') zero_le)
  have hB (t : ℝ) (ht' : t ∈ Icc t₀ t₁) : ‖v t 0‖ ≤ ‖v tb 0‖₊ := by exact_mod_cast hb ht'
  obtain ⟨Φ,hP,hPi,htraj⟩ := compact_flow_bilipschitz v ht K ‖v tb 0‖₊ hL hCt hB
  exact ⟨_,Φ,hP,hPi,htraj⟩

end Posterior

end
end ColdStartV13.GainGlobal
