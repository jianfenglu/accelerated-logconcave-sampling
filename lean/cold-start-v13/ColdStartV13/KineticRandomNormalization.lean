import ColdStartV13.StandardAxiomAudit
import ColdStartV13.Lyapunov

/-! Normalize a randomized current with budgeted transport error. -/
namespace ColdStartV13.KineticRandomNormalization
open ColdStartV13.Lyapunov
noncomputable section

def unitClip (a x : ℝ) : ℝ := max (-a) (min a x)

theorem unitClip_abs_le {a x : ℝ} (ha : 0 ≤ a) : |unitClip a x| ≤ a := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by linarith only [ha]) (min_le_left _ _)⟩

theorem unitClip_change_le {a x e : ℝ} (_ha : 0 ≤ a) (he : 0 ≤ e)
    (hx : |x| ≤ a+e) : |unitClip a x-x| ≤ e := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  unfold unitClip
  apply abs_le.mpr
  constructor
  · have hMin : x-e ≤ min a x := le_min (by linarith only [hu]) (sub_le_self _ he)
    linarith only [hMin.trans (le_max_right (-a) (min a x))]
  · have hUp : max (-a) (min a x) ≤ x+e :=
      max_le (by linarith only [hl]) ((min_le_right a x).trans (le_add_of_nonneg_right he))
    linarith only [hUp]

theorem near_optimal_root_le {hx k d ε : ℝ} (hx₀ : 0 ≤ hx) (hk : 0 ≤ k)
    (hd : 0 ≤ d) (hsmall : d ≤ ε^4) :
    2*Real.sqrt ((hx+d)*k) ≤ 2*Real.sqrt (hx*k)+ε^2*(1+k) := by
  have h₀ : 0 ≤ hx*k := mul_nonneg hx₀ hk
  have h₁ : 0 ≤ d*k := mul_nonneg hd hk
  have h2 : Real.sqrt ((hx+d)*k) ≤ Real.sqrt (hx*k)+Real.sqrt (d*k) := by
    rw [add_mul]
    have hh : 0 ≤ Real.sqrt (hx*k)+Real.sqrt (d*k) := by positivity
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hh).mp
    rw [Real.sq_sqrt (add_nonneg h₀ h₁)]
    nlinarith only [Real.sq_sqrt h₀,Real.sq_sqrt h₁,
      mul_nonneg (Real.sqrt_nonneg (hx*k)) (Real.sqrt_nonneg (d*k))]
  have h3 : Real.sqrt d ≤ ε^2 := by
    have h := Real.sqrt_le_sqrt hsmall
    rw [show ε^4 = (ε^2)^2 by ring,Real.sqrt_sq (sq_nonneg ε)] at h
    exact h
  have h4 : 2*Real.sqrt k ≤ 1+k := by
    nlinarith only [sq_nonneg (Real.sqrt k-1),Real.sq_sqrt hk]
  rw [Real.sqrt_mul hd] at h2
  nlinarith only [h2,mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg k),
    mul_le_mul_of_nonneg_left h4 (sq_nonneg ε)]

/-- Clip the normalized current to the same Young envelope as in the
manuscript; the exact cost of clipping depends only on ε₀² and 1+K. -/
def normalizedCurrent (ξ hx k q : ℝ) := unitClip (2*Real.sqrt (hx*k)) (ξ*q)/ξ

theorem normalized_current_bound {ξ hx k q : ℝ}
    (hξ : 0 < ξ) (hx₀ : 0 ≤ hx) (hk : 0 ≤ k) :
    |ξ*normalizedCurrent ξ hx k q| ≤ hx+k := by
  rw [normalizedCurrent, mul_div_cancel₀ _ hξ.ne']
  have hYoung : 2*Real.sqrt (hx*k) ≤ hx+k := by
    rw [Real.sqrt_mul hx₀]
    nlinarith only [sq_nonneg (Real.sqrt hx-Real.sqrt k),Real.sq_sqrt hx₀,Real.sq_sqrt hk]
  exact (unitClip_abs_le (by positivity)).trans hYoung

theorem normalization_change {ξ hx k d q ε : ℝ}
    (hξ : 0 < ξ) (hx₀ : 0 ≤ hx) (hk : 0 ≤ k) (hd : 0 ≤ d) (hsmall : d ≤ ε^4)
    (hQ : |ξ*q| ≤ 2*Real.sqrt ((hx+d)*k)) :
    |ξ*(normalizedCurrent ξ hx k q-q)| ≤ ε^2*(1+k) := by
  rw [mul_sub,normalizedCurrent,mul_div_cancel₀ _ hξ.ne']
  exact unitClip_change_le (by positivity) (by positivity)
    (hQ.trans (near_optimal_root_le hx₀ hk hd hsmall))

/-- Minor variant of the original scalar absorber that leaves room for
the additional factor 6 on the perturbation from near-optimal plans. -/
theorem contract_slack410 {ξ ε hx k R G B hs hs' q q' : ℝ}
    (s : Step ξ ε hx k R G B hs hs' q)
    (hsmall : ε^2 ≤ ξ/524288)
    (hcurrent : ξ*(q'-q) ≤ -(ξ*hs)/16+410*(R+G+ξ*B+ε^2*(1+(hx+k)))) :
    energy ξ hs' q' ≤ (1-ξ/131072)*energy ξ hs q+2*ε^2 := by
  have hR : 0 ≤ R := (mul_nonneg s.ξ_pos.le s.k_nonneg).trans s.reg
  have hH : hx+k ≤ 4*hs := by linarith only [s.lower,s.hx_nonneg,hR]
  have hs₀ : 0 ≤ hs := by linarith only [hH,s.hx_nonneg,s.k_nonneg]
  have hN := mul_nonneg (sq_nonneg ε)
    (add_nonneg zero_le_one (add_nonneg s.hx_nonneg s.k_nonneg))
  have hAbsorb : energy ξ hs' q'-energy ξ hs q ≤ -(ξ*hs)/32768+2*(ε^2*(1+(hx+k))) := by
    unfold energy
    linarith only [s.drop,hcurrent,hN,hR,s.g_nonneg,mul_nonneg s.ξ_pos.le s.gap_nonneg]
  linarith only [hAbsorb,mul_le_mul_of_nonneg_left hH (sq_nonneg ε),
    mul_le_mul_of_nonneg_right hsmall hs₀,mul_le_mul_of_nonneg_left s.compare.2 s.ξ_pos.le]

/-- The near-optimal cost and error in both clipped currents are absorbed
without changing the original contraction or additive noise constants.
The single scalar k' is the averaged output conditional momentum entropy. -/
theorem contract_clipped_current {ξ ε hx k R G B hs hs' q q' raw raw' D₁ D₂ k' vI C e d : ℝ}
    (s : Step ξ ε hx k R G B hs hs' q)
    (hsmall : ε^2 ≤ ξ/524288) (hk'₀ : 0 ≤ k')
    (hk' : ξ*k' ≤ G)
    (hd : 0 ≤ d) (hD : d ≤ ε^4) (he : ξ*e ≤ ε^2)
    (hclip : |ξ*(q-raw)| ≤ ε^2*(1+k)) (hclip' : |ξ*(q'-raw')| ≤ ε^2*(1+k'))
    (ha : D₁ ≤ G+k'+(hs'-hs)+(hs-hx))
    (hheat : ξ*D₂ ≤ 6*G) (hFisher : ξ*vI ≤ 256*R)
    (hShift : ξ*C ≤ 2*Real.sqrt ((hx+d)*k))
    (hraw : raw'-raw ≤ -hx/8+D₁/2+3*D₂/2+B+vI+3*ξ*C+e) :
    (hs/2 ≤ energy ξ hs q ∧ energy ξ hs q ≤ 2*hs) ∧
      energy ξ hs' q' ≤ (1-ξ/131072)*energy ξ hs q+2*ε^2 := by
  let δ := ε^2
  let S := e+3*δ*(1+k)+δ*(2+k+k')/ξ
  have hξ := s.ξ_pos
  have hδ : 0 ≤ δ := sq_nonneg ε
  have hd' : δ ≤ ξ := by dsimp [δ]; linarith only [hsmall,hξ.le]
  have hC := hShift.trans (near_optimal_root_le s.hx_nonneg s.k_nonneg hd hD)
  have hCorr : ξ*((q'-q)-(raw'-raw)) ≤ δ*(2+k+k') := by
    have h1 := (abs_le.mp hclip).1
    have h2 := (abs_le.mp hclip').2
    dsimp only [δ]
    linarith only [h1,h2]
  have hCorr' : (q'-q)-(raw'-raw) ≤ δ*(2+k+k')/ξ := by
    exact (le_div_iff₀ hξ).mpr (by rwa [mul_comm])
  have hshift : q'-S-q ≤ -hx/8+D₁/2+3*D₂/2+B+vI+6*Real.sqrt (hx*k) := by
    dsimp only [S,δ] at *
    linarith only [hraw,hC,hCorr']
  have hMean := s.meanCurrent hk' ha hheat hFisher hshift
  have hid : ξ*S = ξ*e+ξ*(3*δ*(1+k))+δ*(2+k+k') := by
    unfold S
    rw [mul_add,mul_add,mul_div_cancel₀ _ hξ.ne']
  have hScale : ξ*(3*δ*(1+k)) ≤ 3*δ*(1+k) :=
    mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by norm_num) hδ) (by linarith only [s.k_nonneg])) s.ξ_le
  have hPost : δ*k' ≤ G := (mul_le_mul_of_nonneg_right hd' hk'₀).trans hk'
  have hS : ξ*S ≤ 6*δ*(1+(hx+k))+G := by
    rw [hid]
    have hX := mul_nonneg hδ s.hx_nonneg
    have hK := mul_nonneg hδ s.k_nonneg
    dsimp only [δ] at *
    linarith only [he,hScale,hPost,hX,hK,sq_nonneg ε]
  have hR : 0 ≤ R := (mul_nonneg s.ξ_pos.le s.k_nonneg).trans s.reg
  have hB : 0 ≤ ξ*B := mul_nonneg hξ.le s.gap_nonneg
  refine ⟨s.compare,contract_slack410 s hsmall ?_⟩
  dsimp only [δ] at hS
  linarith only [hMean,hS,hR,hB,s.g_nonneg]

end
end ColdStartV13.KineticRandomNormalization

#print axioms ColdStartV13.KineticRandomNormalization.normalization_change
#print axioms ColdStartV13.KineticRandomNormalization.contract_clipped_current

#assert_standard_axioms ColdStartV13.KineticRandomNormalization.normalization_change
#assert_standard_axioms ColdStartV13.KineticRandomNormalization.contract_clipped_current
