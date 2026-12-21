import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticRandomNormalization
import ColdStartV13.KineticAverages

/-! Genuine probability-fibre averaging of pointwise kinetic estimates. -/
namespace ColdStartV13.KineticRandomAveragedClosure
open MeasureTheory Filter
open ColdStartV13.Lyapunov ColdStartV13.KineticRandomNormalization
open scoped MeasureTheory
noncomputable section

/-- An explicit positive half-cost tolerance, uniform along the step
and small enough for both appearances of near-optimality. -/
theorem choose_kinetic_tolerance {m ell ξ ε : ℝ}
    (hm : 0 < m) (hell : 0 < ell) (hξ : 0 < ξ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ m*η ≤ ε^4 ∧ ξ*(8*η/ell^2) ≤ ε^2 := by
  let a := ε^4/m
  let b := ell^2*ε^2/(8*ξ)
  refine ⟨min a b,lt_min (by unfold a; positivity) (by unfold b; positivity),?_,?_⟩
  · have h := (le_div_iff₀ hm).mp (min_le_left a b)
    simpa only [mul_comm] using h
  · have h := (le_div_iff₀ (show 0 < 8*ξ by positivity)).mp (min_le_right a b)
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hell)).mpr
    convert h using 1 <;> ring

/-- Average the true normalized output current over the length law.
The extra near-optimal plan cost and both current normalizations are
absorbed in the same source Lyapunov with the original constants. -/
theorem contract_of_fibre_randomized {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν]
    {qout hxout D₁ D₂ gap FI G Kout hsout : S→ℝ}
    {q ξ ε hx k C R hs e d : ℝ}
    (hS : Step ξ ε hx k R (∫ s, G s ∂ν) (∫ s, gap s ∂ν)
      hs (∫ s, hsout s ∂ν) (normalizedCurrent ξ hx k q))
    (hsmall : ε^2 ≤ ξ/524288) (he : ξ*e ≤ ε^2) (hd : 0 ≤ d) (hds : d ≤ ε^4)
    (hQ : Integrable qout ν) (hA : Integrable D₁ ν) (hD : Integrable D₂ ν)
    (hB : Integrable gap ν) (hV : Integrable FI ν)
    (hG : Integrable G ν) (hK : Integrable Kout ν) (hhs : Integrable hsout ν)
    (hX₀ : ∀ᵐ s ∂ν, 0 ≤ hxout s) (hK₀ : ∀ᵐ s ∂ν, 0 ≤ Kout s)
    (hXM : Measurable hxout) (hKM : Measurable Kout) (hQM : Measurable qout)
    (hInputQ : |ξ*q| ≤ 2*Real.sqrt ((hx+d)*k))
    (hOutputQ : ∀ᵐ s ∂ν, |ξ*qout s| ≤ 2*Real.sqrt ((hxout s+d)*Kout s))
    (hShift : ξ*C ≤ 2*Real.sqrt ((hx+d)*k))
    (hPoint : ∀ᵐ s ∂ν, qout s-q ≤ -hx/8+D₁ s/2+3*D₂ s/2+gap s+FI s+3*ξ*C+e)
    (hHeat : ∀ᵐ s ∂ν, ξ*D₂ s ≤ 6*G s)
    (hFisher : ∀ᵐ s ∂ν, ξ*FI s ≤ 256*R)
    (hMomentum : ∀ᵐ s ∂ν, ξ*Kout s ≤ G s)
    (hEntropy : ∀ᵐ s ∂ν, D₁ s ≤ G s+Kout s+hsout s-hx) :
    let qi := normalizedCurrent ξ hx k q
    let qo := fun s => normalizedCurrent ξ (hxout s) (Kout s) (qout s)
    (hs/2 ≤ energy ξ hs qi ∧ energy ξ hs qi ≤ 2*hs) ∧
      energy ξ (∫ s, hsout s ∂ν) (∫ s, qo s ∂ν) ≤
        (1-ξ/131072)*energy ξ hs qi+2*ε^2 := by
  dsimp only
  let w := fun s => normalizedCurrent ξ (hxout s) (Kout s) (qout s)
  let δ := ε^2
  let E := fun s => δ*(1+Kout s)
  have hE : Integrable E ν := ((integrable_const 1).add hK).const_mul δ
  have hξ := hS.ξ_pos
  have hDiff : ∀ᵐ s ∂ν, |ξ*(w s-qout s)| ≤ E s := by
    filter_upwards [hX₀,hK₀,hOutputQ] with s hx' hk' hq'
    exact normalization_change hξ hx' hk' hd hds hq'
  have hWM : Measurable w := by
    unfold w normalizedCurrent unitClip
    fun_prop
  have hDiffM : Integrable (fun s => ξ*(w s-qout s)) ν := by
    apply hE.mono' ((hWM.sub hQM).const_mul ξ).aestronglyMeasurable
    simpa only [Real.norm_eq_abs,Pi.sub_apply,EventuallyLE] using hDiff
  have hW : Integrable w ν := by
    have h := (hDiffM.div_const ξ).add hQ
    refine h.congr (Eventually.of_forall fun s => ?_)
    change ξ*(w s-qout s)/ξ+qout s = w s
    rw [mul_comm ξ,mul_div_cancel_right₀ _ hξ.ne',sub_add_cancel]
  have hEN : (∫ s, E s ∂ν) = δ*(1+∫ s, Kout s ∂ν) := by
    unfold E
    rw [integral_const_mul,integral_add (integrable_const 1) hK,
      integral_const,probReal_univ,one_smul]
  have hClip : |ξ*((∫ s, w s ∂ν)-(∫ s, qout s ∂ν))| ≤ δ*(1+∫ s, Kout s ∂ν) := by
    rw [← integral_sub hW hQ,← integral_const_mul,← hEN]
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae hDiffM.norm hE
    filter_upwards [hDiff] with s hs'
    simpa only [Real.norm_eq_abs] using hs'
  have hClip0 := normalization_change hξ hS.hx_nonneg hS.k_nonneg hd hds hInputQ
  have hKmean : 0 ≤ ∫ s, Kout s ∂ν := integral_nonneg_of_ae hK₀
  have hMo := integral_mono_ae (hK.const_mul ξ) hG hMomentum
  rw [integral_const_mul] at hMo
  have hHt := integral_mono_ae (hD.const_mul ξ) (hG.const_mul 6) hHeat
  rw [integral_const_mul,integral_const_mul] at hHt
  have hFt := integral_mono_ae (hV.const_mul ξ) (integrable_const (256*R)) hFisher
  rw [integral_const_mul,integral_const,probReal_univ,one_smul] at hFt
  have hGK := hG.add hK
  have hGE := hGK.add hhs
  have hEnt := integral_mono_ae hA (hGE.sub (integrable_const hx)) hEntropy
  simp only [Pi.sub_apply,Pi.add_apply] at hEnt
  have hSub : (∫ s, G s+Kout s+hsout s-hx ∂ν) =
      (∫ s, G s+Kout s+hsout s ∂ν)-(∫ _ : S, hx ∂ν) := integral_sub hGE (integrable_const hx)
  have hEadd : (∫ s, G s+Kout s+hsout s ∂ν) =
      (∫ s, G s+Kout s ∂ν)+(∫ s, hsout s ∂ν) := integral_add hGK hhs
  rw [hSub,hEadd,integral_add hG hK,integral_const,probReal_univ,one_smul] at hEnt
  have addI {f g : S→ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
      (∫ s, f s+g s ∂ν) = (∫ s, f s ∂ν)+(∫ s, g s ∂ν) := integral_add hf hg
  have hQ1 : Integrable (fun s => -hx/8+D₁ s/2) ν :=
    (integrable_const (-hx/8)).add (hA.div_const 2)
  have hQ2 : Integrable (fun s => -hx/8+D₁ s/2+3*D₂ s/2) ν :=
    hQ1.add ((hD.const_mul 3).div_const 2)
  have hQ3 : Integrable (fun s => -hx/8+D₁ s/2+3*D₂ s/2+gap s) ν := hQ2.add hB
  have hQ4 : Integrable (fun s => -hx/8+D₁ s/2+3*D₂ s/2+gap s+FI s) ν := hQ3.add hV
  have hQ5 : Integrable (fun s => -hx/8+D₁ s/2+3*D₂ s/2+gap s+FI s+3*ξ*C) ν :=
    hQ4.add (integrable_const (3*ξ*C))
  have hQp := integral_mono_ae (hQ.sub (integrable_const q)) (hQ5.add (integrable_const e)) hPoint
  simp only [Pi.sub_apply,Pi.add_apply] at hQp
  rw [integral_sub hQ (integrable_const q),addI hQ5 (integrable_const e),
    addI hQ4 (integrable_const (3*ξ*C)),addI hQ3 hV,
    addI hQ2 hB,addI hQ1 ((hD.const_mul 3).div_const 2),
    addI (integrable_const (-hx/8)) (hA.div_const 2),integral_div,integral_div,
    integral_const_mul] at hQp
  simp only [integral_const,probReal_univ,one_smul] at hQp
  have hDiEq : (∫ s, 3*D₂ s/2 ∂ν) = 3*(∫ s, D₂ s ∂ν)/2 := by
    rw [integral_div,integral_const_mul]
  rw [hDiEq] at hQp
  have hEnt' : (∫ x, D₁ x ∂ν) ≤ (∫ s, G s ∂ν)+(∫ s, Kout s ∂ν)+
      ((∫ s, hsout s ∂ν)-hs)+(hs-hx) := by linarith only [hEnt]
  exact contract_clipped_current hS hsmall hKmean hMo hd hds he hClip0 hClip
    hEnt' hHt hFt hShift hQp

end
end ColdStartV13.KineticRandomAveragedClosure

#print axioms ColdStartV13.KineticRandomAveragedClosure.contract_of_fibre_randomized

#assert_standard_axioms ColdStartV13.KineticRandomAveragedClosure.choose_kinetic_tolerance
#assert_standard_axioms ColdStartV13.KineticRandomAveragedClosure.contract_of_fibre_randomized
#print axioms ColdStartV13.KineticRandomAveragedClosure.choose_kinetic_tolerance
