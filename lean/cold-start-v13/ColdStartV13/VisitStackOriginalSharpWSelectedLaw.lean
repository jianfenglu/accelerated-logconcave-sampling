import ColdStartV13.VisitStackOriginalSelectedSharpWOmega
import ColdStartV13.VisitTerminalOriginalNoisyRealization
import ColdStartV13.VisitStackAuxiliaryBPSelectedDeck
import ColdStartV13.VisitStackAuxiliaryFixedLengthLikelihood
import ColdStartV13.VisitTerminalScheduledSourceEntropy

namespace ColdStartV13.VisitStackOriginalSharpWSelectedLaw
open Set MeasureTheory InformationTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLayers
open ColdStartV13.VisitTerminalFullArrayPack (native pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitTriangularTrace (extend)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.GibbsCurvature
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (cost)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "P" => X×X

/-- The physical terminal chart, its actual no-shear deck, and the
whole fixed-length likelihood family are selected from the original
history. No extra chart price, probability or likelihood premise
remains for this exact Ω W component of the original array estimate. -/
theorem actual (D : Data d) (g₁ g₂ : ℝ) :
    let h := D.H-1
    let ξ := Precision.ξ D.A D.k D.κ
    let ν := heatLaw (gibbs (scaledPotential D.U D.a)) 1
    let S := State d (M D.p h)
    ∃ (H : D.H=h+1) (C : S≃S) (E₀ : B D.p h d≃B D.p h d),
      C=native (E₀.trans (shearPack (1/2))) ∧
      (∀x : S,let z:=draw g₁ g₂ (pack D.p h d x)
        (C x).1=rootReadout D.frame g₁ g₂ 1 z ∧
        (C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x) ∧
        ∀w : VisitTerminalAllNodeTape.N D.p h,
          (peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x))=
            actualLocalReadout D.frame g₁ g₂ w.val zeroGain z) ∧
      ∀ (history : ℕ→ℝ×ℝ) (step : ℕ),
      let Λ := phaseLaw D.frame h ξ history (step+1)
      let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame h ξ history (step+1)).1
      ∃ k : ℝ→Joint X→ℝ,
        (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
          (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
            (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p)) ∧
        ∀ (t : ℝ), t∈Icc 0 (1/2) → ∀ (_choice : D.ClockChoice)
          (Ipos : ℝ≥0∞) (ζ : Reduction D.p D.H) (v : ℝ→ℝ→Fin (M D.p h)→ℝ),
          (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→∑j,(v s p j)^2≤4) →
          (∫⁻ s,∫⁻ p,let q := max 10 p
              let b := column (H ▸ ζ : Reduction D.p (h+1)) s q
              ∫⁻ y,cost (native E₀) (v s q) b (k q) q y ∂observed Λ ζ s q H (native E₀)
            ∂bracketMeasure D.L ∂survivalMeasure d step)≤
            ENNReal.ofReal (D.q⁻¹^100*D.a)*bill D step Λ ν Ipos := by
  intro h ξ ν S
  obtain ⟨_,hReal⟩ := VisitTerminalOriginalNoisyRealization.actual
  obtain ⟨H,hξ,C,hNative,_,hI,hInv,_,_,hRows,_⟩ := hReal D
  obtain ⟨E,hC,_⟩ := hNative
  have hh : h≤D.k := (Nat.sub_le D.H 1).trans (show D.H≤D.k from Nat.div_le_self _ _)
  obtain ⟨c,θ₀,θ,hChart,hC₀,hI₀,_,_,_,_,_,_,_,_,_,_,_⟩ :=
    VisitStackAuxiliaryBPSelectedDeck.actual D H hh g₁ g₂ C ⟨E,hC⟩
      (fun x=>(hRows g₁ g₂ x).1) (fun x=>(hRows g₁ g₂ x).2.1) (fun x=>(hRows g₁ g₂ x).2.2)
      hI hInv
  let R := extend (Equiv.refl X) (id : X→X) (fun z=>(θ₀ z).toEquiv)
  let E₀ := (full level c (fun i z=>(θ i z).toEquiv) h).trans
    (Equiv.prodCongr R (Equiv.refl (VisitTerminalAllNodeTape.N D.p h→P)))
  refine ⟨H,C,E₀,hChart,hRows g₁ g₂,?_⟩
  intro history step Λ hΛ
  let μ := gibbs (scaledPotential D.U D.a)
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable D.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le D.hk)) D.hsc D.hU.continuous D.x₀ D.hmode))
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw μ 1
  have hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤ :=
    (VisitTerminalScheduledSourceEntropy.actual D.frame h hξ history step μ).1
  obtain ⟨k,hk⟩ := VisitStackAuxiliaryFixedLengthLikelihood.actual D.frame h hξ history step
  refine ⟨k,hk,?_⟩
  intro t ht choice Ipos ζ v hv
  exact VisitStackOriginalSelectedSharpWOmega.actual D g₁ g₂ step ht choice H C E₀ hChart
    (hC₀.of_le (by norm_num)) hI₀.continuous
    (fun x=>(hRows g₁ g₂ x).1) (fun x=>(hRows g₁ g₂ x).2.1) (fun x=>(hRows g₁ g₂ x).2.2)
    Λ ν hKL Ipos ζ k (fun p hp=>(hk p hp).1) (fun p hp=>(hk p hp).2.1)
    (fun p hp=>(hk p hp).2.2) v hv

end
end ColdStartV13.VisitStackOriginalSharpWSelectedLaw
#print axioms ColdStartV13.VisitStackOriginalSharpWSelectedLaw.actual
