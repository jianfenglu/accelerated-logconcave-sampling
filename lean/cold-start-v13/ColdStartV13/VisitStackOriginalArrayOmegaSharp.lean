import ColdStartV13.VisitStackAuxiliaryOriginalArrayOmegaBound
import ColdStartV13.VisitStackOriginalSelectedSharpWPointwise

namespace ColdStartV13.VisitStackOriginalArrayOmegaSharp
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledHstarPrice.Data (pricePolynomial)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitTerminalAllNodeTape (B N)
open ColdStartV13.VisitTerminalFullArrayPack (native)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.ComparisonTableTree (radius_bounds)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthWholeArrayOmega (measureCost)
open ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff (readMark)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (cost)
open ColdStartV13.VisitStackAuxiliaryBPActualRootView (rootView)
open ColdStartV13.VisitStackAuxiliaryBPActualRowView (localView)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitTerminalAllMarkOmega (budget charge)
open scoped ENNReal ContDiff BigOperators
noncomputable section
local notation "X" d:max => Space d

/-- Same selected physical terminal deck: the sharp native W theorem fills
its exact wide callback before original Ω integration. Only the genuinely
separate weighted correction L remains as a price input. -/
theorem actual (g₁ g₂ : ℝ) :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (step : ℕ) {t : ℝ},t∈Set.Icc (0:ℝ) (1/2) →
      ∀ (u : C.ClockChoice) (Λ : Measure ((X d)×(X d))) [IsProbabilityMeasure Λ]
        (ν : Measure (X d)) [IsProbabilityMeasure ν]
        (_hKL : klDiv Λ (ν.prod (stdGaussian (X d)))≠⊤) (Ipos : ℝ≥0∞)
        (ζ : Reduction C.p C.H),
      let h := C.H-1
      let H : C.H=h+1 := by
        have hK:=C.k16
        dsimp [h,Data.H]
        omega
      ∀ (E₀ : B C.p h d≃B C.p h d) (Cpost : State d (M C.p h)≃State d (M C.p h)),
        Cpost=native (E₀.trans (shearPack (1/2))) →
        ContDiff ℝ 2 (native E₀) → Continuous (native E₀).symm →
        (∀ x,(Cpost x).1=rootReadout C.frame g₁ g₂ 1 (draw g₁ g₂ (ColdStartV13.VisitTerminalFullArrayPack.pack C.p h d x))) →
        (∀ x,(Cpost x).1=x.1+(1/2:ℝ) • peek (slot none) (Cpost x)) →
        (∀ x,∀ w : N C.p h,
          (peek (slot (some (.inl w))) (Cpost x),peek (slot (some (.inr w))) (Cpost x))=
            actualLocalReadout C.frame g₁ g₂ w.val zeroGain (draw g₁ g₂ (ColdStartV13.VisitTerminalFullArrayPack.pack C.p h d x))) →
      let E := native E₀
      ∀ (θ₀ : (X d)→(X d)≃ᵐ(X d)),VisitCoefficientInitialNativeLag.Matches C t θ₀ →
        ∀ (θ : N C.p h→(X d)→((X d)×(X d))≃ᵐ((X d)×(X d))),
          (∀ w,let i := root C w
            let a := branch C H w
            let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
            VisitCoefficientLocalNativeLag.Matches C hr.1 hr.2 false (u i a) (θ w)) →
       ∀ (J : (X d)→ℝ),ContDiff ℝ 2 J → ∀ (k : ℝ→Joint (X d)→ℝ),
         (∀ p,10≤p→ContDiff ℝ 2 (k p)) → (∀ p,10≤p→∀v,0<k p v) →
         (∀ p,10≤p→(momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
            (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (X d))) (k p)) →
       ∀ (v : ℝ→ℝ→Fin (M C.p h)→ℝ),
         (∀ s∈Set.Icc (0:ℝ) (1/16),∀ p,10≤p→∑j,(v s p j)^2≤4) →
       ∀ (P : ℝ≥0∞),P≠⊤→
       ∀ (L : ℝ→ℝ→State d (M C.p h)→ℝ≥0∞),
         (∀ s∈Set.Icc (0:ℝ) (1/16),∀ p,10≤p→Measurable (L s p)) →
         (∀ s∈Set.Icc (0:ℝ) (1/16),∀ p,10≤p→
           let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
           let m₀ := rootView C t E θ₀ (rel J (k p) b)
           let m := fun w=>localView C w g₁ g₂ E (θ w) false (rel J (k p) b)
           ∀ y,L s p y≤P*(ENNReal.ofReal (‖m₀ (pack y)‖^2)+∑w,ENNReal.ofReal (‖m w (pack y)‖^2))) →
         let W := fun s p=>cost E (v s p) (column (H ▸ ζ : Reduction C.p (h+1)) s p) (k p) p
         (∫⁻ s,∫⁻ p,measureCost C H t u Λ ζ E s (max 10 p) (L s (max 10 p)) (W s (max 10 p))
           ∂bracketMeasure C.L ∂ClockSurvivalTablePrice.survivalMeasure d step)≤
           ((P+1)*charge C.q+ENNReal.ofReal (C.q⁻¹^100)*pricePolynomial C.q⁻¹)*ENNReal.ofReal C.a*budget C step Λ ν Ipos := by
  obtain ⟨Amin,hAmin⟩ := VisitStackAuxiliaryOriginalArrayOmegaBound.actual
  refine ⟨Amin,?_⟩
  intro d C hA step t ht u Λ _ ν _ hKL Ipos ζ h H E₀ Cpost hChart hE hI hY hZ hRows E
    θ₀ hθ₀ θ hθ J hJ k hk hkP hLaw v hv P hP L hL hLGeom
  let Q := ENNReal.ofReal (C.q⁻¹^100)
  have hSharp : ENNReal.ofReal (C.q⁻¹^100*C.a)=Q*ENNReal.ofReal C.a :=
    ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr C.frame.q_pos.le) _)
  apply hAmin C hA step ht u Λ ν hKL Ipos ζ E hE hI g₁ g₂ θ₀ hθ₀ θ hθ
    J hJ k hk hkP hLaw v P Q hP ENNReal.ofReal_ne_top L hL hLGeom
  intro s hs p hp x y
  rw [←hSharp]
  exact VisitStackOriginalSelectedSharpWPointwise.actual C g₁ g₂ ht u ν H Cpost E₀ hChart
    (hE.differentiable (by norm_num)) hY hZ hRows x (readMark C (Λ.condKernel x) ζ s p y)
    y (v s p) (hv s hs p hp)

end
end ColdStartV13.VisitStackOriginalArrayOmegaSharp
#print axioms ColdStartV13.VisitStackOriginalArrayOmegaSharp.actual
