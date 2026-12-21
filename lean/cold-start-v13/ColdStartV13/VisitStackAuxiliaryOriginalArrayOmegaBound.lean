import ColdStartV13.VisitStackAuxiliaryFixedLengthWholeArrayOmega
import ColdStartV13.VisitTerminalOriginalArrayOmegaMerge
import ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical

namespace ColdStartV13.VisitStackAuxiliaryOriginalArrayOmegaBound
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledHstarPrice.Data (pricePolynomial)
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.ComparisonTableTree (radius_bounds)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthWholeArrayOmega (measureCost)
open ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff (readMark markRow)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement cost measurable_cost)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitStackAuxiliaryBPActualRootView (rootView)
open ColdStartV13.VisitStackAuxiliaryBPActualRowView (localView)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitTerminalAllMarkOmega (budget charge)
open scoped ENNReal ContDiff
noncomputable section
local notation "X" d:max => Space d

/-- Whole original-array Ω consumption for the terminal Φ₁⁰ deck.
All three kinds of cost share the same actual phase and coefficient-one
wide source. Only the native pointwise tested geometry and its corrected
score identification are external; no analytic price is assumed. -/
theorem actual :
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
      ∀ (E : State d (M C.p h)≃State d (M C.p h)),ContDiff ℝ 2 E → Continuous E.symm →
      ∀ (g₁ g₂ : ℝ) (θ₀ : (X d)→(X d)≃ᵐ(X d)),VisitCoefficientInitialNativeLag.Matches C t θ₀ →
        ∀ (θ : N C.p h→(X d)→((X d)×(X d))≃ᵐ((X d)×(X d))),
          (∀ w,let i := root C w
            let a := branch C H w
            let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
            VisitCoefficientLocalNativeLag.Matches C hr.1 hr.2 false (u i a) (θ w)) →
       ∀ (J : (X d)→ℝ),ContDiff ℝ 2 J → ∀ (k : ℝ→Joint (X d)→ℝ),
         (∀ p,10≤p→ContDiff ℝ 2 (k p)) → (∀ p,10≤p→∀v,0<k p v) →
         (∀ p,10≤p→(momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
            (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (X d))) (k p)) →
       ∀ (v : ℝ→ℝ→Fin (M C.p h)→ℝ) (P Q : ℝ≥0∞),P≠⊤→Q≠⊤→
       ∀ (L : ℝ→ℝ→State d (M C.p h)→ℝ≥0∞),
         (∀ s∈Set.Icc (0:ℝ) (1/16),∀ p,10≤p→Measurable (L s p)) →
         (∀ s∈Set.Icc (0:ℝ) (1/16),∀ p,10≤p→
           let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
           let m₀ := rootView C t E θ₀ (rel J (k p) b)
           let m := fun w=>localView C w g₁ g₂ E (θ w) false (rel J (k p) b)
           ∀ y,L s p y≤P*(ENNReal.ofReal (‖m₀ (pack y)‖^2)+∑w,ENNReal.ofReal (‖m w (pack y)‖^2))) →
         (∀ s∈Set.Icc (0:ℝ) (1/16),∀ p,10≤p→∀ x (y : ArraySpace (Total C.p C.H+1) d),
           ENNReal.ofReal (‖displacement E (v s p) (take H (x,y))
             (readMark C (Λ.condKernel x) ζ s p y)‖^2)≤
             (Q*ENNReal.ofReal C.a)*weighted t (fun j=>markRow C t u (Λ.condKernel x) x ζ s p j y)) →
         let W := fun s p=>cost E (v s p) (column (H ▸ ζ : Reduction C.p (h+1)) s p) (k p) p
         (∫⁻ s,∫⁻ p,measureCost C H t u Λ ζ E s (max 10 p) (L s (max 10 p)) (W s (max 10 p))
           ∂bracketMeasure C.L ∂ClockSurvivalTablePrice.survivalMeasure d step)≤
           ((P+1)*charge C.q+Q*pricePolynomial C.q⁻¹)*ENNReal.ofReal C.a*budget C step Λ ν Ipos := by
  obtain ⟨Amin,hAmin⟩ := VisitTerminalOriginalArrayOmegaMerge.actual
  refine ⟨Amin,?_⟩
  intro d C hA step t ht u Λ _ ν _ hKL Ipos ζ h H E hE hI g₁ g₂ θ₀ hθ₀ θ hθ J hJ
    k hk hkP hLaw v P Q hP hQ L hL hLGeom hWGeom W
  let V := fun s p=>measureCost C H t u Λ ζ E s p (L s p) (W s p)
  have hP1 : P+1≠⊤ := ENNReal.add_ne_top.mpr ⟨hP,by norm_num⟩
  have hQA : Q*ENNReal.ofReal C.a≠⊤ := ENNReal.mul_ne_top hQ ENNReal.ofReal_ne_top
  refine (hAmin C hA step ht u Λ ν hKL Ipos ζ (fun _=>false) (P+1)
    (Q*ENNReal.ofReal C.a) hP1 hQA V ?_).trans_eq ?_
  · intro s hs p hp
    have hW : Measurable (W s p) := measurable_cost E hE hI _ _ (k p) (hk p hp) (hkP p hp) p
    have hRead := VisitStackAuxiliaryFixedLengthNativeMark.at_keep Λ C.p1 ζ H hs hp E
      (k p) (hk p hp) (hkP p hp) (hLaw p hp)
    apply VisitStackAuxiliaryFixedLengthWholeArrayOmega.at_length C H ht u Λ ζ hs hp E hE.continuous hI P
      (Q*ENNReal.ofReal C.a) hP hQA (L s p) (W s p) (hL s hs p hp) hW g₁ g₂ θ₀ hθ₀ θ hθ
      J hJ (k p) (hk p hp) (hkP p hp) (hLaw p hp) (hLGeom s hs p hp)
    filter_upwards [hRead] with x hx
    intro y
    dsimp only [W,cost]
    rw [E.symm_apply_apply,hx y]
    exact hWGeom s hs p hp x y
  · ring

end
end ColdStartV13.VisitStackAuxiliaryOriginalArrayOmegaBound
#print axioms ColdStartV13.VisitStackAuxiliaryOriginalArrayOmegaBound.actual
