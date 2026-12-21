import ColdStartV13.VisitTerminalBetaGaussianDensityJet

namespace ColdStartV13.VisitTerminalBetaGaussianNeighborhood
open Real Set Filter
open ColdStartV13.VisitTerminalBetaGaussianJet
open scoped Topology
noncomputable section

/-- All coefficient bounds of the original moving normalized Gaussian
hold on one β-neighborhood. The local lower variance, normalizer and
center-rate bounds come from strict positivity at the literal finite-p
sample, not a compact extra noise assumption. -/
theorem actual (k K χ : ℝ) {b : ℝ} (hb : b≠0) (hK : 0<K) (hv : 0<var χ b) :
    ∃ D : Set ℝ, D∈𝓝 b ∧
    ∃ v₀ V N₀ N₁ M M' H : ℝ, 0<v₀ ∧ 0<N₀ ∧ 0≤M ∧ 0≤M' ∧ 0≤H ∧
    ∀ t∈D, t≠0 ∧ v₀≤var χ t ∧ var χ t≤V ∧
      N₀≤K*(var χ t)^k ∧ K*(var χ t)^k≤N₁ ∧
      |t|+|t⁻¹-t|≤M ∧ 1+|1+(t^2)⁻¹|≤M' ∧ |varDeriv χ t|≤H := by
  let v := var χ
  let N := fun t=>K*(v t)^k
  let C := fun t : ℝ=>|t|+ |t⁻¹-t|
  let C' := fun t : ℝ=>1+ |1+(t^2)⁻¹|
  let H := fun t=>|varDeriv χ t|
  have hV : ContinuousAt v b := (variance_derivative χ hb).continuousAt
  have hN : ContinuousAt N b := by
    exact (((variance_derivative χ hb).rpow_const (p:=k) (Or.inl hv.ne')).const_mul K).continuousAt
  have hNpos : 0 < N b := mul_pos hK (rpow_pos_of_pos hv _)
  have hb₂ : b^2≠0 := pow_ne_zero _ hb
  have hC : ContinuousAt C b := by dsimp only [C]; fun_prop (disch:=assumption)
  have hC' : ContinuousAt C' b := by dsimp only [C']; fun_prop (disch:=assumption)
  have hH : ContinuousAt H b := by dsimp only [H,varDeriv]; fun_prop (disch:=assumption)
  have he₀ : ∀ᶠ t : ℝ in 𝓝 b, t≠0 := isOpen_ne.mem_nhds hb
  have he₁ : ∀ᶠ t in 𝓝 b, v b/2<v t :=
    hV.tendsto.eventually_const_lt (by change var χ b/2<var χ b; linarith)
  have he₂ : ∀ᶠ t in 𝓝 b, v t<v b+1 :=
    hV.tendsto.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one)
  have he₃ : ∀ᶠ t in 𝓝 b, N b/2<N t :=
    hN.tendsto.eventually_const_lt (by linarith)
  have he₄ : ∀ᶠ t in 𝓝 b, N t<N b+1 :=
    hN.tendsto.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one)
  have he₅ : ∀ᶠ t in 𝓝 b, C t<C b+1 :=
    hC.tendsto.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one)
  have he₆ : ∀ᶠ t in 𝓝 b, C' t<C' b+1 :=
    hC'.tendsto.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one)
  have he₇ : ∀ᶠ t in 𝓝 b, H t<H b+1 :=
    hH.tendsto.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one)
  have hCap : ∀ᶠ t in 𝓝 b, t≠0 ∧ v b/2≤v t ∧ v t≤v b+1 ∧
      N b/2≤N t ∧ N t≤N b+1 ∧ C t≤C b+1 ∧ C' t≤C' b+1 ∧ H t≤H b+1 := by
    filter_upwards [he₀,he₁,he₂,he₃,he₄,he₅,he₆,he₇] with t h0 h1 h2 h3 h4 h5 h6 h7
    exact ⟨h0,h1.le,h2.le,h3.le,h4.le,h5.le,h6.le,h7.le⟩
  exact ⟨_,hCap,v b/2,v b+1,N b/2,N b+1,C b+1,C' b+1,H b+1,
    (by change 0<var χ b/2; positivity),by positivity,
    (by dsimp [C];positivity),(by dsimp [C'];positivity),(by dsimp [H];positivity),fun _ ht=>ht⟩

end
end ColdStartV13.VisitTerminalBetaGaussianNeighborhood
#print axioms ColdStartV13.VisitTerminalBetaGaussianNeighborhood.actual
