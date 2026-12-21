import ColdStartV13.ExactLMCMixing

/-!
# Scalar integrating factor with an upper right endpoint bound
-/

namespace ColdStartV13.EulerRightEndpointDecay

open Set Filter
open ColdStartV13.ExactLMCMixing
open scoped Topology

/-- Integration from time zero needs an upper one-sided entropy bound,
not two-sided continuity of the interpolation. -/
theorem decay_of_right_endpoint {K e : ℝ → ℝ} {a b h : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hc : ContinuousOn K (Ioc 0 h))
    (hd : ∀ t ∈ Ioo 0 h, ∃ k', HasDerivAt K k' t ∧ k' ≤ -a*K t+b)
    (he : Tendsto e (𝓝[>] 0) (𝓝 0))
    (hK : ∀ᶠ t in 𝓝[>] 0, K t ≤ K 0 + e t) :
    K h ≤ Real.exp (-a*h)*K 0 + (1-Real.exp (-a*h))*(b/a) := by
  let F := fun t => Real.exp (-a*(h-t))*(K 0+e t)+(1-Real.exp (-a*(h-t)))*(b/a)
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 h := by
    have h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < h :=
      (eventually_lt_nhds hh).filter_mono nhdsWithin_le_nhds
    exact h₀.and h₁
  have hbound : ∀ᶠ t in 𝓝[>] (0:ℝ), K h ≤ F t := by
    filter_upwards [ht,hK] with t ht hu
    let G := K ∘ (fun s : ℝ => t+s)
    have hth : 0 ≤ h-t := by linarith [ht.2]
    have hc' : ContinuousOn G (Icc 0 (h-t)) := by
      apply hc.comp ((continuous_const.add continuous_id).continuousOn)
      intro s hs
      change 0 < t+s ∧ t+s ≤ h
      exact ⟨by linarith [ht.1,hs.1],by linarith [hs.2]⟩
    have hd' : ∀ s ∈ Ioo 0 (h-t), ∃ k', HasDerivAt G k' s ∧ k' ≤ -a*G s+b := by
      intro s hs
      obtain ⟨k',hk,hk'⟩ := hd (t+s) ⟨by linarith [ht.1,hs.1],by linarith [hs.2]⟩
      refine ⟨k',?_,hk'⟩
      have hS := hk.scomp s ((hasDerivAt_id' s).const_add t)
      simpa only [G,one_smul] using hS
    have hdec := decay_on_step ha hth hc' hd'
    have hg : G (h-t) = K h := by unfold G; rw [Function.comp_apply]; congr 1; ring
    have hg0 : G 0 = K t := by simp [G]
    rw [hg,hg0] at hdec
    exact hdec.trans (add_le_add (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le) le_rfl)
  have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hE : Tendsto (fun t : ℝ => Real.exp (-a*(h-t))) (𝓝[>] 0)
      (𝓝 (Real.exp (-a*h))) := by
    have hA := (tendsto_const_nhds (x:=(-a))).mul ((tendsto_const_nhds (x:=h)).sub ht0)
    simpa only [sub_zero,Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp hA)
  have hFt : Tendsto F (𝓝[>] 0) (𝓝 (Real.exp (-a*h)*K 0 + (1-Real.exp (-a*h))*(b/a))) := by
    unfold F
    have h := (hE.mul ((tendsto_const_nhds (x:=K 0)).add he)).add
      (((tendsto_const_nhds (x:=(1:ℝ))).sub hE).mul (tendsto_const_nhds (x:=b/a)))
    simpa only [add_zero] using h
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hFt hbound

end ColdStartV13.EulerRightEndpointDecay
