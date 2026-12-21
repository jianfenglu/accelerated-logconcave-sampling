import ColdStartV13.KineticClosure

/-!
# Absorb the explicitly budgeted near-optimal endpoint cost

Each transported endpoint can lose its half-cost tolerance divided
by b² in the transport lower bound. Both costs still cancel. A uniform
slack propagates through both normalized averages as a constant, then
adds only the corresponding coefficient in the Lyapunov recurrence.
-/
namespace ColdStartV13.KineticRandomSlack
open MeasureTheory Filter
open ColdStartV13.Lyapunov ColdStartV13.KineticVariance ColdStartV13.KineticAverages
open scoped MeasureTheory
noncomputable section

theorem transport_cancel_with_slack {A h hx Rz Rb L zW bW bP gap vI e : ℝ}
    (h₁ : Rb-e ≤ A-h-zW+Rz) (h₂ : Rz+h/2-e ≤ A-L+bW+Rb)
    (hplane : hx-gap-vI ≤ L+(bP-bW)) :
    zW-bP ≤ -hx/2+(A-hx)/2+3*(A-h)/2+gap+vI+2*e := by
  linarith only [h₁,h₂,hplane]

/-- One selected plan per endpoint, with half-quadratic cost tolerance η
and physical length b≥ell/2. The total current slack is at most 8η/ell². -/
theorem current_pointwise_random {ξ ell b A h hx L Rz Rb zW bW bP gap vI Q Qout η : ℝ}
    (hell : 0 < ell) (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (hb : ell/2 ≤ b ∧ b ≤ ell)
    (hhx : 0 ≤ hx) (hA₁ : hx ≤ A) (hA₂ : h ≤ A) (hgap : 0 ≤ gap) (hI : 0 ≤ vI)
    (hη : 0 ≤ η)
    (h₁ : Rb-η/b^2 ≤ A-h-zW+Rz) (h₂ : Rz+h/2-η/b^2 ≤ A-L+bW+Rb)
    (hplane : hx-gap-vI ≤ L+(bP-bW))
    (href : zW-bP = ell/b*((refresh ξ)⁻¹*Qout-Q)) :
    Qout-refresh ξ*Q ≤ -hx/8+(A-hx)/2+3*(A-h)/2+gap+vI+8*η/ell^2 := by
  have he : 0 ≤ η/b^2 := by positivity
  have h := current_pointwise hell hξ hξ₁ hb hhx
    (hA₁.trans (le_add_of_nonneg_right he)) (hA₂.trans (le_add_of_nonneg_right he)) hgap hI
    (show Rb ≤ (A+η/b^2)-h-zW+Rz by linarith only [h₁])
    (show Rz+h/2 ≤ (A+η/b^2)-L+bW+Rb by linarith only [h₂]) hplane href
  have hb' : 0 < b := (div_pos hell (by norm_num : 0 < (2:ℝ))).trans_le hb.1
  have hsq : ell^2 ≤ 4*b^2 := by
    have hs := (sq_le_sq₀ (by positivity : 0 ≤ ell/2) hb'.le).mpr hb.1
    nlinarith only [hs]
  have hError : 2*(η/b^2) ≤ 8*η/ell^2 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos hb') (sq_pos_of_pos hell)]
    nlinarith only [mul_le_mul_of_nonneg_left hsq hη]
  linarith only [h,hError]

/-- The variance normalization integrates the extra constant exactly. -/
theorem fixed_length_average_random {q qout D V : ℝ→ℝ} {ell ξ b C hx D₁ B e : ℝ}
    (hell : 0 < ell) (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hb : ell/2 ≤ b ∧ b ≤ ell)
    (hM : Measurable q) (hC : ∀ u ∈ Set.Icc 0 (ell^2/ξ+b^2), |q u| ≤ C)
    (hqout : IntervalIntegrable qout volume 0 (ell^2/ξ))
    (hD : IntervalIntegrable D volume 0 (ell^2/ξ))
    (hV : IntervalIntegrable V volume 0 (ell^2/ξ))
    (hP : ∀ u ∈ Set.Icc 0 (ell^2/ξ),
      qout u-refresh ξ*q (u+b^2) ≤ -hx/8+D₁/2+3*D u/2+B+V u+e) :
    avg (ell^2/ξ) qout - avg (ell^2/ξ) q ≤
      -hx/8+D₁/2+3*avg (ell^2/ξ) D/2+B+avg (ell^2/ξ) V+3*ξ*C+e := by
  have h' : IntervalIntegrable (fun u => V u+e) volume 0 (ell^2/ξ) :=
    hV.add intervalIntegrable_const
  have h := fixed_length_average (hx:=hx) (D₁:=D₁) (B:=B) hell hξ hξ₁ hb hM hC hqout hD h'
    (fun u hu => by linarith only [hP u hu])
  have hT : ell^2/ξ ≠ 0 := by positivity
  have hC' : avg (ell^2/ξ) (fun u => V u+e) = avg (ell^2/ξ) V+e := by
    unfold avg
    rw [intervalIntegral.integral_add hV intervalIntegrable_const,add_div,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm (ell^2/ξ),
      mul_div_cancel_right₀ _ hT]
  rw [hC'] at h
  linarith only [h]

/-- After averaging over lengths, the randomized transport slack changes
the energy only by ξe/2048. Requiring ξe≤ε₀² gives the same contraction
rate and an absolute 3ε₀² additive remainder. The current normalization
bound required by Step is retained explicitly. -/
theorem contract_of_fibre_estimates_random {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν]
    {qout D₁ D₂ gap FI G Kout hsout : S→ℝ}
    {q ξ ε hx k C R hs e : ℝ}
    (hS : Step ξ ε hx k R (∫ s, G s ∂ν) (∫ s, gap s ∂ν)
      hs (∫ s, hsout s ∂ν) q)
    (hsmall : ε^2 ≤ ξ/524288) (he : ξ*e ≤ ε^2)
    (hQ : Integrable qout ν) (hA : Integrable D₁ ν) (hD : Integrable D₂ ν)
    (hB : Integrable gap ν) (hV : Integrable FI ν)
    (hG : Integrable G ν) (hK : Integrable Kout ν) (hhs : Integrable hsout ν)
    (hShift : ξ*C ≤ 2*Real.sqrt (hx*k))
    (hPoint : ∀ᵐ s ∂ν, qout s-q ≤ -hx/8+D₁ s/2+3*D₂ s/2+gap s+FI s+3*ξ*C+e)
    (hHeat : ∀ᵐ s ∂ν, ξ*D₂ s ≤ 6*G s)
    (hFisher : ∀ᵐ s ∂ν, ξ*FI s ≤ 256*R)
    (hMomentum : ∀ᵐ s ∂ν, ξ*Kout s ≤ G s)
    (hEntropy : ∀ᵐ s ∂ν, D₁ s ≤ G s+Kout s+hsout s-hx) :
    (hs/2 ≤ energy ξ hs q ∧ energy ξ hs q ≤ 2*hs) ∧
      energy ξ (∫ s, hsout s ∂ν) (∫ s, qout s ∂ν) ≤
        (1-ξ/131072)*energy ξ hs q+3*ε^2 := by
  let Q := fun s => qout s-e
  have hQI : Integrable Q ν := hQ.sub (integrable_const e)
  have hP : ∀ᵐ s ∂ν, Q s-q ≤ -hx/8+D₁ s/2+3*D₂ s/2+gap s+FI s+3*ξ*C :=
    hPoint.mono (fun s h => by dsimp only [Q]; linarith only [h])
  have H := KineticClosure.contract_of_fibre_estimates ν hS hsmall hQI hA hD hB hV hG hK hhs
    hShift hP hHeat hFisher hMomentum hEntropy
  refine ⟨H.1,?_⟩
  have hQmean : (∫ s, Q s ∂ν) = (∫ s, qout s ∂ν)-e := by
    dsimp only [Q]
    rw [integral_sub hQ (integrable_const e),integral_const,probReal_univ,one_smul]
  have hid : energy ξ (∫ s, hsout s ∂ν) (∫ s, qout s ∂ν) =
      energy ξ (∫ s, hsout s ∂ν) (∫ s, Q s ∂ν) + ξ*e/2048 := by
    rw [hQmean]
    unfold energy
    ring
  rw [hid]
  linarith only [H.2,he,sq_nonneg ε]

end
end ColdStartV13.KineticRandomSlack

#print axioms ColdStartV13.KineticRandomSlack.current_pointwise_random
#print axioms ColdStartV13.KineticRandomSlack.fixed_length_average_random
#print axioms ColdStartV13.KineticRandomSlack.contract_of_fibre_estimates_random
