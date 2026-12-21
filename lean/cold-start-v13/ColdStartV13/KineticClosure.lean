import ColdStartV13.KineticAverages

/-! The combined v13 scalar closure after actual averaging. -/
namespace ColdStartV13.KineticClosure
open ColdStartV13.Lyapunov ColdStartV13.KineticAverages
open MeasureTheory Filter
open scoped MeasureTheory
noncomputable section

/-- Given the physical current and losses on each length fibre, the
averaged edrop inequality implies the kinetic contraction. The only
entropy upper estimate assumed here is the actual fibrewise inequality
Aₛ−H_X ≤ Gₛ+K₊+Hsharp₊−H_X, prior to integration. -/
theorem contract_of_fibre_estimates {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν]
    {qout D₁ D₂ gap FI G Kout hsout : S→ℝ}
    {q ξ ε hx k C R hs : ℝ}
    (hS : Step ξ ε hx k R (∫ s, G s ∂ν) (∫ s, gap s ∂ν)
      hs (∫ s, hsout s ∂ν) q)
    (hsmall : ε^2 ≤ ξ/524288)
    (hQ : Integrable qout ν) (hA : Integrable D₁ ν) (hD : Integrable D₂ ν)
    (hB : Integrable gap ν) (hV : Integrable FI ν)
    (hG : Integrable G ν) (hK : Integrable Kout ν) (hhs : Integrable hsout ν)
    (hShift : ξ*C ≤ 2*Real.sqrt (hx*k))
    (hPoint : ∀ᵐ s ∂ν, qout s-q ≤ -hx/8+D₁ s/2+3*D₂ s/2+gap s+FI s+3*ξ*C)
    (hHeat : ∀ᵐ s ∂ν, ξ*D₂ s ≤ 6*G s)
    (hFisher : ∀ᵐ s ∂ν, ξ*FI s ≤ 256*R)
    (hMomentum : ∀ᵐ s ∂ν, ξ*Kout s ≤ G s)
    (hEntropy : ∀ᵐ s ∂ν, D₁ s ≤ G s+Kout s+hsout s-hx) :
    (hs/2 ≤ energy ξ hs q ∧ energy ξ hs q ≤ 2*hs) ∧
      energy ξ (∫ s, hsout s ∂ν) (∫ s, qout s ∂ν) ≤
        (1-ξ/131072)*energy ξ hs q+2*ε^2 := by
  obtain ⟨hcurrent,hheat,hFi,hMo⟩ :=
    average_lengths ν hQ hA hD hB hV hG hK hShift hPoint hHeat hFisher hMomentum
  have ha := integral_mono_ae hA (((hG.add hK).add hhs).sub (integrable_const hx)) hEntropy
  have addI {f g : S→ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
      (∫ s, f s+g s ∂ν) = (∫ s, f s ∂ν)+(∫ s, g s ∂ν) := integral_add hf hg
  have hs₀ : Integrable (fun s : S => G s+Kout s) ν := hG.add hK
  have hs₁ : Integrable (fun s : S => G s+Kout s+hsout s) ν := hs₀.add hhs
  have hsub : (∫ s, G s+Kout s+hsout s-hx ∂ν) =
      (∫ s, G s+Kout s+hsout s ∂ν)-(∫ _ : S, hx ∂ν) :=
    integral_sub hs₁ (integrable_const hx)
  simp only [Pi.sub_apply,Pi.add_apply] at ha
  rw [hsub,addI hs₀ hhs,addI hG hK,
    integral_const,probReal_univ,one_smul] at ha
  refine hS.kinetic hsmall hMo ?_ hheat hFi hcurrent
  linarith only [ha]

end
end ColdStartV13.KineticClosure
