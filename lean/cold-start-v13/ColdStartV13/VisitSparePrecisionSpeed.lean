import ColdStartV13.VisitSparePhysical
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exact precision speed of the analytical spare OU observation

The retained square mass is denoted by c. The actual and reduced
retained columns have c ≤ 1/128. These are the constants needed in
the hypotheses of "One Gaussian observation"; no score estimate is
assumed or claimed.
-/

namespace ColdStartV13.VisitSparePrecisionSpeed

open Real VisitSparePhysical

noncomputable section

def spareVariance (c p : ℝ) : ℝ := p/(1+p)-c

def spareLogGain (c p : ℝ) : ℝ :=
  log (√(spareVariance c p)/√(1-c))

theorem spare_variance_bounds {c p : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (hp : 10 ≤ p) :
    9/10 ≤ spareVariance c p ∧ spareVariance c p ≤ 1 := by
  have hD : 0 < 1+p := by linarith
  have hlo : 10/11 ≤ p/(1+p) := (le_div_iff₀ hD).mpr (by linarith)
  have hhi : p/(1+p) ≤ 1 := (div_le_iff₀ hD).mpr (by linarith)
  unfold spareVariance
  constructor <;> linarith

private theorem spareVariance_deriv {c p : ℝ} (hp : 10 ≤ p) :
    HasDerivAt (spareVariance c) ((1+p)^2)⁻¹ p := by
  have hN : 1+p ≠ 0 := by linarith
  have hD : HasDerivAt (fun r : ℝ => 1+r) 1 p := by
    convert ((hasDerivAt_id p).const_add (1:ℝ)) using 1
    rfl
  have h := ((hasDerivAt_id p).div hD hN).sub_const c
  convert h using 1
  · rfl
  · change ((1+p)^2)⁻¹ = (1*(1+p)-p*1)/(1+p)^2
    ring

theorem spare_log_gain_deriv {c p : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (hp : 10 ≤ p) :
    HasDerivAt (spareLogGain c) (1/(2*(1+p)^2*spareVariance c p)) p := by
  have hv : 0 < spareVariance c p := by linarith [(spare_variance_bounds hc₀ hc₁ hp).1]
  have hr : 0 < √(spareVariance c p) := Real.sqrt_pos.mpr hv
  have hR : 0 < √(1-c) := Real.sqrt_pos.mpr (by linarith)
  have hDiv : 0 < √(spareVariance c p)/√(1-c) := div_pos hr hR
  have h := ((((spareVariance_deriv (c:=c) hp).sqrt hv.ne').div_const (√(1-c))).log hDiv.ne')
  convert h using 1
  · rfl
  · field_simp
    nlinarith [Real.sq_sqrt hv.le]

theorem spare_observation_bounds {c p : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (hp : 10 ≤ p) :
    let α := √(spareVariance c p)/√(1-c)
    (1/2 ≤ α ∧ α ≤ 1) ∧
    (1-α^2 = 1/((1+p)*(1-c))) ∧
    (1/(2*p) ≤ 1-α^2) ∧
    (1/(8*p^2) ≤ deriv (spareLogGain c) p ∧
      deriv (spareLogGain c) p ≤ 1/p^2) := by
  dsimp only
  set α := √(spareVariance c p)/√(1-c)
  obtain ⟨hvlo,hvhi⟩ := spare_variance_bounds hc₀ hc₁ hp
  have hv : 0 < spareVariance c p := by linarith
  have hr : 0 < (1-c) := by linarith
  have hP : 0 < 1+p := by linarith
  have hp' : 0 < p := by linarith
  have hα₀ : 0 ≤ α := by unfold α; positivity
  have hα : α^2 = spareVariance c p / (1-c) := by
    unfold α
    rw [div_pow,Real.sq_sqrt hv.le,Real.sq_sqrt hr.le]
  have hA : 1-α^2 = 1/((1+p)*(1-c)) := by
    rw [hα]
    unfold spareVariance
    field_simp
    ring
  have hLower : 1/(2*p) ≤ 1-α^2 := by
    rw [hA]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ ≤ (1+p)*1 := by gcongr; linarith
      _ ≤ _ := by linarith
  have hAlo : 1/2 ≤ α := by
    have ha2 : 1/4 ≤ α^2 := by
      rw [hα]
      apply (le_div_iff₀ hr).mpr
      linarith
    nlinarith
  have hAhi : α ≤ 1 := by
    have h := div_pos one_pos (mul_pos hP hr)
    nlinarith
  rw [(spare_log_gain_deriv hc₀ hc₁ hp).deriv]
  refine ⟨⟨hAlo,hAhi⟩, hA,hLower, ?_,?_⟩
  · apply one_div_le_one_div_of_le (by positivity)
    have hP2 : (1+p)^2 ≤ (2*p)^2 := pow_le_pow_left₀ hP.le (by linarith) 2
    calc
      _ ≤ 2*(2*p)^2*1 := by gcongr
      _ = _ := by ring
  · apply one_div_le_one_div_of_le (by positivity)
    have hPP : p^2 ≤ (1+p)^2 := pow_le_pow_left₀ hp'.le (by linarith) 2
    calc
      _ ≤ 2*p^2*(9/10) := by nlinarith
      _ ≤ _ := by gcongr

theorem spareLogGain_matches_column {m : ℕ} (e : Fin m → ℝ) (j : Fin m)
    (he : 0 < e j) {p : ℝ} (hp : 0 ≤ p) :
    spareLogGain (1-(e j)^2) p = log (spareGain e j (precisionGain p)) := by
  have hQ : 0 ≤ p/(1+p) := by positivity
  have hE : 1-(1-(e j)^2) = (e j)^2 := by ring
  unfold spareLogGain spareVariance spareGain precisionGain
  rw [hE,Real.sqrt_sq he.le,Real.sq_sqrt hQ]

theorem actual_spare_gain_speed {p : ℕ} (hp : 1 ≤ p) (H : ℕ) (g₁ g₂ : ℝ) {u : ℝ}
    (hu : 10 ≤ u) :
    let e := VisitArrayConditioning.actualDirection p H g₁ g₂
    let j := spareID p H
    HasDerivAt (fun u => log (spareGain e j (precisionGain u)))
      (1/(2*(1+u)^2*spareVariance (1-(e j)^2) u)) u := by
  dsimp only
  let e := VisitArrayConditioning.actualDirection p H g₁ g₂
  let j := spareID p H
  obtain ⟨hr,hr0,hr1⟩ := spareSize_budget hp H g₁ g₂
  have hLo : 0 ≤ 1-(e j)^2 := sub_nonneg.mpr hr1
  have hHi : 1-(e j)^2 ≤ 1/128 := by
    change 127/128 ≤ (e j)^2 at hr0
    linarith
  refine (spare_log_gain_deriv hLo hHi hu).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show 0 < u by linarith)] with r hr'
  exact (spareLogGain_matches_column e j hr (show 0 < r from hr').le).symm

end
end ColdStartV13.VisitSparePrecisionSpeed
