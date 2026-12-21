import ColdStartV13.CompactPathSmooth
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Filter Set
open scoped Topology ContDiff

namespace ColdStartV13.AngularPositivePaths

noncomputable section

private def positiveClip (ε x : ℝ) :=
  ε + Real.smoothTransition ((x-ε)/ε) * (x-ε)

private theorem positiveClip_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 < positiveClip ε x := by
  by_cases hx : x ≤ ε
  · rw [positiveClip,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hε.le),zero_mul,add_zero]
    exact hε
  · unfold positiveClip
    exact add_pos_of_pos_of_nonneg hε
      (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (le_of_not_ge hx)))

private theorem positiveClip_eq {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : 2*ε ≤ x) :
    positiveClip ε x = x := by
  rw [positiveClip,Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).2 (by linarith)),
    one_mul]; ring

private theorem positiveClip_contDiff (ε : ℝ) (n : ℕ) :
    ContDiff ℝ n (positiveClip ε) := by unfold positiveClip; fun_prop

universe u
variable {Ω X : Type*} {E F : Type u} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Local smooth substitution for the actual positive radicand/width
chart. The positive clip is only used for the proof and is exactly
the identity simultaneously on all path times in the neighborhood. -/
theorem positive_path_contDiffAt (n : ℕ) {G : ℝ × E → F}
    (hG : ContDiffOn ℝ n G (Ioi 0 ×ˢ univ)) {P : X → C(Ω,ℝ × E)} {x₀ : X}
    (hP : ContDiffAt ℝ n P x₀)
    {m : ℝ} (hm : 0<m) (hmP : ∀ s, m ≤ (P x₀ s).1)
    {Q : X → C(Ω,F)}
    (hQ : ∀ᶠ x in 𝓝 x₀, ∀ s, Q x s = G (P x s)) :
    ContDiffAt ℝ n Q x₀ := by
  let ε : ℝ := m/4
  have hε : 0<ε := by dsimp [ε]; positivity
  let K : ℝ × E → ℝ × E := fun q => (positiveClip ε q.1,q.2)
  have hK : ContDiff ℝ n K :=
    ((positiveClip_contDiff ε n).comp contDiff_fst).prodMk contDiff_snd
  have hGK : ContDiff ℝ n (G ∘ K) := by
    rw [← contDiffOn_univ]
    exact hG.comp hK.contDiffOn (fun q _ => ⟨positiveClip_pos hε q.1,mem_univ _⟩)
  let W : C(ℝ × E,F) := ⟨G ∘ K,hGK.continuous⟩
  have hWP : ContDiffAt ℝ n (fun x => W.comp (P x)) x₀ :=
    ((ColdStartV13.CompactPathSmooth.postcomp_contDiff n W hGK).contDiffAt).comp x₀ hP
  have hn : ∀ᶠ x in 𝓝 x₀, ‖P x-P x₀‖ < m/2 := by
    have hC : ContinuousAt (fun x => ‖P x - P x₀‖) x₀ :=
      (hP.continuousAt.sub continuousAt_const).norm
    have h₀ : ‖P x₀-P x₀‖ < m/2 := by simp [half_pos hm]
    exact hC.eventually_lt continuousAt_const h₀
  apply hWP.congr_of_eventuallyEq
  filter_upwards [hQ,hn] with x hx hnx
  apply ContinuousMap.ext
  intro s
  have hd : |(P x s).1-(P x₀ s).1| < m/2 := by
    have hle : ‖(P x s - P x₀ s).1‖ ≤ ‖P x s - P x₀ s‖ := le_max_left _ _
    exact (hle.trans ((P x - P x₀).norm_coe_le_norm s)).trans_lt hnx
  have hval : 2*ε ≤ (P x s).1 := by
    dsimp [ε]
    linarith [(abs_lt.mp hd).1,hmP s]
  have hKx : K (P x s) = P x s := by simp [K,positiveClip_eq hε hval]
  exact (hx s).trans (show G (P x s) = G (K (P x s)) by rw [hKx])

end

end ColdStartV13.AngularPositivePaths
