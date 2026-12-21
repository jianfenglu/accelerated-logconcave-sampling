import ColdStartV13.GainSkewAllOrders
import ColdStartV13.OrderedGainLaw

/-! Spatial smoothness of the genuine two-leg ordered posterior read,
at arbitrary signed angle and every positive-radius prefix. -/

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
namespace ColdStartV13.GainOrderedSpaceAll

noncomputable section

open ColdStartV13.GainAngleRead ColdStartV13.GainPath ColdStartV13.GainFlow
open ColdStartV13.GainCenterField ColdStartV13.GainSkewAllOrders
open ColdStartV13.GainActualForwardClock ColdStartV13.OrderedGainLaw
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open private verticalGain_deriv horizontalGain_deriv from ColdStartV13.OrderedGainLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

set_option maxHeartbeats 800000 in
theorem v13_ordered_force_space_order (n : ℕ) {U : E→ℝ} {κ a r s b e : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hbs : s < b)
    (he : 0 < e) (x : E)
    (A : ℝ→ℝ→E→E→E) (hA₀ : ∀ θ x w, A 0 θ x w = w)
    (hPos : ∀ u ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → 0 < 1-u^2-θ^2)
    (hDt : ∀ u ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → ∀ y w,
      HasDerivAt (fun v => A v θ y w)
        (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
          (r*Real.sqrt (1-u^2-θ^2)) (y+(r*u) • A u θ y w)) u)
    (θ t : ℝ) (hθ : |θ| ≤ e) (hθb : |θ| < b) (ht : t ∈ Icc 0 s) :
    let F := scaledPotential U a
    let μ := gibbs F
    ContDiff ℝ (n:WithTop ℕ∞) (fun z : E×E => orderedForce A (meanForce μ F) r x z.1 z.2 t θ) := by
  intro F μ
  have hb : 0 < b := hs.trans hbs
  have hθ0 : |(0:ℝ)| ≤ e := by simpa using he.le
  have hθ1 : θ^2 < 1 := by
    have h := hPos 0 ⟨by linarith,hb⟩ θ hθ
    nlinarith
  let L := fun z : E×E => (z.1,A θ 0 x z.2)
  have hLC : ContDiff ℝ (n:WithTop ℕ∞) L := by
    let G := verticalGain θ
    have hG : ContDiff ℝ ((n:WithTop ℕ∞)+1) G :=
      contDiff_const.prodMk (contDiff_const.mul contDiff_id)
    have hGD (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : G u ∈ disk := by
      have hmul : |θ*u| ≤ |θ| := by
        rw [abs_mul,abs_of_nonneg hu.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hu.2
      have hh := pow_le_pow_left₀ (abs_nonneg _) hmul 2
      simp only [sq_abs] at hh
      simpa [G,verticalGain,disk] using hh.trans_lt hθ1
    let Y := fun (p : State E) (u : ℝ) => (p.2.1,A (θ*u) 0 p.1 p.2.2)
    have hY (p : State E) :
        Y p 0 = p.2 ∧ ∀ u ∈ Icc (0:ℝ) 1, HasDerivWithinAt (Y p)
          (actualVelocity μ F r p.1 G u (Y p u)) (Icc 0 1) u := by
      refine ⟨by simp [Y,hA₀],fun u hu => ?_⟩
      have hmul : |θ*u| < b := by
        rw [abs_mul,abs_of_nonneg hu.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans_lt hθb
      have hd := ((hDt (θ*u) (abs_lt.mp hmul) 0 hθ0 p.1 p.2.2).scomp u
        ((hasDerivAt_id u).const_mul θ))
      have hh := ((hasDerivAt_const u p.2.1).prodMk hd).hasDerivWithinAt (s:=Icc 0 1)
      simpa [Y,G,actualVelocity,pairForce,verticalGain,verticalGain_deriv,radius,
        smul_smul,mul_comm,mul_left_comm,mul_assoc] using hh
    obtain ⟨_,hC⟩ := v13_gain_path_order n hk ha hr hr1 hU hsc hLip x₀ hmode G hG
      (by norm_num : (0:ℝ) < 1) hGD Y hY
    simpa only [L,Y,mul_one,Function.comp_def] using ((hC 1 (by norm_num)).1.comp
      (contDiff_const.prodMk (g:=id) contDiff_id) :
        ContDiff ℝ (n:WithTop ℕ∞) (fun z : E×E => Y (x,z) 1))
  let H := horizontalGain θ
  have hHC : ContDiff ℝ ((n:WithTop ℕ∞)+1) H := contDiff_id.prodMk contDiff_const
  have hHI (u : ℝ) (hu : u ∈ Icc 0 s) : H u ∈ disk := by
    have h := hPos u ⟨by linarith [hu.1],hu.2.trans_lt hbs⟩ θ hθ
    change u^2+θ^2 < 1
    linarith
  let D := fun (p : State E) (u : ℝ) => (A u θ (p.1+(r*θ) • p.2.2) p.2.1,p.2.2)
  have hD (p : State E) : D p 0 = p.2 ∧ ∀ u ∈ Icc 0 s, HasDerivWithinAt (D p)
      (actualVelocity μ F r p.1 H u (D p u)) (Icc 0 s) u := by
    refine ⟨by simp [D,hA₀],fun u hu => ?_⟩
    have h := (hDt u ⟨by linarith [hu.1],hu.2.trans_lt hbs⟩ θ hθ
      (p.1+(r*θ) • p.2.2) p.2.1).prodMk (hasDerivAt_const u p.2.2)
    simpa [D,H,horizontalGain,horizontalGain_deriv,actualVelocity,pairForce,radius,smul_add,
      smul_smul,add_assoc,add_left_comm,add_comm,sub_sub] using h.hasDerivWithinAt (s:=Icc 0 s)
  obtain ⟨_,hC⟩ := v13_gain_path_order n hk ha hr hr1 hU hsc hLip x₀ hmode H hHC hs hHI D hD
  have hR : ContDiff ℝ (n:WithTop ℕ∞) (fun z : E×E => D (x,L z) t) :=
    (hC t ht).1.comp (contDiff_const.prodMk hLC)
  let c := fun z : E×E => x+(r*θ) • (L z).2+(r*t) • (D (x,L z) t).1
  have hc : ContDiff ℝ (n:WithTop ℕ∞) c :=
    (contDiff_const.add (contDiff_const.smul (contDiff_snd.comp hLC))).add
      (contDiff_const.smul (contDiff_fst.comp hR))
  let q := r*Real.sqrt (1-t^2-θ^2)
  have hq : 0 < q :=
    mul_pos hr (Real.sqrt_pos.mpr (hPos t ⟨by linarith [ht.1],ht.2.trans_lt hbs⟩ θ hθ))
  have hf := actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode n
  have h := hf.comp (s:=univ) (contDiff_const.prodMk (f:=fun _ : E×E => q) hc).contDiffOn
      (fun _ _ => show q ∈ Ioi (0:ℝ) ∧ _ ∈ (univ : Set E) from ⟨hq,mem_univ _⟩)
  change ContDiff ℝ (n:WithTop ℕ∞) (fun z => meanForce μ F q (c z))
  exact contDiffOn_univ.mp h

end
end ColdStartV13.GainOrderedSpaceAll
