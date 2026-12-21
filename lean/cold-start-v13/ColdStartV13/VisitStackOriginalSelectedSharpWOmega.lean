import ColdStartV13.VisitStackOriginalSelectedSharpWPointwise
import ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical

namespace ColdStartV13.VisitStackOriginalSelectedSharpWOmega
open Set MeasureTheory InformationTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitTerminalAllNodeTape (B)
open ColdStartV13.VisitTerminalFullArrayPack (native pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff (readMark markRow)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement cost)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Original Ω sharp W on the single selected physical preshear, with
true fixed-length retained momentum and no quantitative geometry
premise. Coherent E₀, its literal observables and the genuine selected
likelihood family are held fixed by the original construction. -/
theorem actual (D : Data d) (g₁ g₂ : ℝ) (step : ℕ)
    {t : ℝ} (ht : t∈Icc 0 (1/2)) (choice : D.ClockChoice) :
    let h := D.H-1
    let S := State d (M D.p h)
    ∀ (height : D.H=h+1)
      (C : S≃S) (E₀ : B D.p h d≃B D.p h d)
      (_hChart : C=native (E₀.trans (shearPack (1/2))))
      (_hE : ContDiff ℝ 2 (native E₀)) (_hI : Continuous (native E₀).symm),
    (∀x : S,(C x).1=rootReadout D.frame g₁ g₂ 1 (draw g₁ g₂ (pack D.p h d x))) →
    (∀x : S,(C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x)) →
    (∀x : S,∀w : N D.p h,
      (peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x))=
        actualLocalReadout D.frame g₁ g₂ w.val zeroGain (draw g₁ g₂ (pack D.p h d x))) →
    ∀ (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
      (_hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction D.p D.H)
      (k : ℝ→Joint X→ℝ) (_hk : ∀ p,10≤p→ContDiff ℝ 2 (k p)) (_hkP : ∀p,10≤p→∀z,0<k p z)
      (_hLaw : ∀ p,10≤p→(momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p))
      (v : ℝ→ℝ→Fin (M D.p h)→ℝ),
      (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→∑j,(v s p j)^2≤4) →
      (∫⁻ s,∫⁻ p,let q := max 10 p
          let b := column (height ▸ ζ : Reduction D.p (h+1)) s q
          ∫⁻ y,cost (native E₀) (v s q) b (k q) q y ∂observed Λ ζ s q height (native E₀)
        ∂bracketMeasure D.L ∂survivalMeasure d step)≤
        ENNReal.ofReal (D.q⁻¹^100*D.a)*bill D step Λ ν Ipos := by
  intro h S height C E₀ hChart hE hI hY hZ hRows Λ hΛ ν hν hKL Ipos ζ k hk hkP hLaw v hv
  let P := ENNReal.ofReal (D.q⁻¹^100*D.a)
  apply VisitStackAuxiliaryFixedLengthOmegaWPhysical.actual D height step ht choice
    Λ ν hKL Ipos ζ (native E₀) hE hI k hk hkP hLaw v P ENNReal.ofReal_ne_top
  intro s hs p hp x y
  let z := readMark D (Λ.condKernel x) ζ s p y
  exact VisitStackOriginalSelectedSharpWPointwise.actual D g₁ g₂ ht choice ν height C E₀ hChart
    (hE.differentiable (by norm_num)) hY hZ hRows x z y (v s p) (hv s hs p hp)

end
end ColdStartV13.VisitStackOriginalSelectedSharpWOmega
#print axioms ColdStartV13.VisitStackOriginalSelectedSharpWOmega.actual
