import ColdStartV13.VisitStackAuxiliaryFixedLengthBankIdentity
import ColdStartV13.VisitCoefficientOriginalOmegaMeas
import ColdStartV13.VisitCoefficientNativeOmegaSum
import ColdStartV13.VisitTerminalAllMarkOmega

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaLag
open Set Finset Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.ComparisonTableTree (radius_bounds)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy deltaEnergy)
open ColdStartV13.VisitCoefficientLocalEndpoint (energy)
open ColdStartV13.VisitCoefficientOmegaResidual (avg supportP)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitStackAuxiliaryBPActualRootView (rootView)
open ColdStartV13.VisitStackAuxiliaryBPActualRowView (localView)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitTerminalAllMarkOmega (budget charge)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen)
open scoped ENNReal ContDiff
noncomputable section
local notation "X" d:max => Space d
local notation "B" d:max => Space d×Space d
local notation "T" d:max => ℝ×(Space d×ℝ)

/-- The genuine Ω-integrated same-chart lag bound. The supplied pointwise
geometric operator factor tests exactly the original root and each true
local mark on the same compact E and likelihood k. Both survival and
precision retain the original measures and their original clipping. -/
theorem actual :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (step : ℕ) {t : ℝ},t∈Icc (0:ℝ) (1/2) →
      ∀ (u : C.ClockChoice) (Λ : Measure ((X d)×(X d))) [IsProbabilityMeasure Λ]
        (ν : Measure (X d)) [IsProbabilityMeasure ν]
        (_hKL : klDiv Λ (ν.prod (stdGaussian (X d)))≠⊤) (Ipos : ℝ≥0∞)
        (ζ : Reduction C.p C.H),
      let h:=C.H-1
      let H : C.H=h+1 := by
        have hK:=C.k16
        dsimp [h,Data.H]
        omega
      ∀ (E : State d (M C.p h)≃State d (M C.p h)),Continuous E → Continuous E.symm →
        ∀ (g₁ g₂ : ℝ) (θ₀ : (X d)→(X d)≃ᵐ(X d)),VisitCoefficientInitialNativeLag.Matches C t θ₀ →
          ∀ (θ : N C.p h→(X d)→(B d)≃ᵐ(B d)),
            (∀ w,let i := root C w
                let a := branch C H w
                let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
                VisitCoefficientLocalNativeLag.Matches C hr.1 hr.2 false (u i a) (θ w)) →
       ∀ (J : (X d)→ℝ),ContDiff ℝ 2 J → ∀ (k : ℝ→Joint (X d)→ℝ),
           (∀ p,10≤p → ContDiff ℝ 2 (k p)) → (∀ p,10≤p → ∀v,0<k p v) →
           (∀ p,10≤p → (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
             (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (X d))) (k p)) →
       ∀ (P : ℝ≥0∞), P≠⊤ → ∀ (cost : ℝ→ℝ→State d (M C.p h)→ℝ≥0∞),
           (∀ s∈Icc (0:ℝ) (1/16),∀ p,10≤p →
             let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
             let m₀ := rootView C t E θ₀ (rel J (k p) b)
             let m := fun w=>localView C w g₁ g₂ E (θ w) false (rel J (k p) b)
             ∀v,cost s p v≤P*(ENNReal.ofReal (‖m₀ (pack v)‖^2)+∑w,ENNReal.ofReal (‖m w (pack v)‖^2))) →
       (∫⁻ s,∫⁻ p,∫⁻ v,cost s (max 10 p) v ∂observed Λ ζ s (max 10 p) H E
          ∂bracketMeasure C.L ∂ClockSurvivalTablePrice.survivalMeasure d step)≤
        P*(charge C.q*ENNReal.ofReal C.a*budget C step Λ ν Ipos) := by
  obtain ⟨Amin,hAmin⟩ := VisitTerminalAllMarkOmega.actual
  refine ⟨Amin,?_⟩
  intro d C hA step t ht u Λ _ ν _ hKL Ipos ζ h H E hE hI g₁ g₂ θ₀ hθ₀ θ hθ J hJ k hk hkP hLaw P hP cost hCost
  have hh : h≤C.k := by dsimp [h,Data.H];omega
  let F : Option (N C.p h)→ℝ→(X d)→ℝ→ℝ≥0∞ :=
    fun j=>j.elim (scoreEnergy C t Λ ζ) (fun w=>energy C u (root C w) (branch C H w) false .lag Λ ζ 1)
  have hF (j : Option (N C.p h)) : Measurable (fun z : T d=>F j (clipLen z.1) z.2.1 (max 10 z.2.2)) := by
    cases j with
    | none => exact (VisitCoefficientOriginalOmegaMeas.initial C ht Λ ζ).1
    | some w => exact VisitCoefficientOriginalOmegaMeas.local_energy C u (root C w) (branch C H w) false .lag Λ ζ
  let V := fun s p=>∫⁻ v,cost s p v ∂observed Λ ζ s p H E
  have hFour : (∫⁻ s,∫⁻ p,V s (max 10 p) ∂bracketMeasure C.L
      ∂ClockSurvivalTablePrice.survivalMeasure d step)≤P*(∑j,avg C step Λ (F j)) := by
    apply VisitCoefficientNativeOmegaSum.pull C step Λ F hF V P hP
    intro s hs
    filter_upwards [supportP C] with p _hp
    let q := max 10 p
    have hq : 10≤q := le_max_left _ _
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s q
    let m₀ := rootView C t E θ₀ (rel J (k q) b)
    let m := fun w=>localView C w g₁ g₂ E (θ w) false (rel J (k q) b)
    let G := fun v : State d (M C.p h)=>ENNReal.ofReal (‖m₀ (pack v)‖^2)+
      ∑w,ENNReal.ofReal (‖m w (pack v)‖^2)
    have hAt := VisitStackAuxiliaryFixedLengthBankIdentity.actual C H hh u Λ ζ hs ht hq E hE hI
      g₁ g₂ θ₀ hθ₀ θ hθ J hJ (k q) (hk q hq) (hkP q hq) (hLaw q hq)
    change (∫⁻ v,G v ∂observed Λ ζ s q H E)=_ at hAt
    change V s q≤P*(∑j,∫⁻ x,F j s x q ∂Λ.fst)
    calc
      _≤∫⁻ v,P*G v ∂observed Λ ζ s q H E := lintegral_mono (hCost s hs q hq)
      _=P*(∑j,∫⁻ x,F j s x q ∂Λ.fst) := by
        rw [lintegral_const_mul' P _ hP,hAt,Fintype.sum_option]
        rfl
  have hSource := hAmin C hA step ht u Λ ν hKL Ipos ζ (fun _=>false)
  refine hFour.trans (mul_le_mul' le_rfl ?_)
  rw [Fintype.sum_option]
  change avg C step Λ (scoreEnergy C t Λ ζ)+
    (∑w : N C.p h,avg C step Λ (energy C u (root C w) (branch C H w) false .lag Λ ζ 1))≤_
  refine le_trans ?_ hSource
  exact add_le_add le_self_add (Finset.sum_le_sum (fun _ _=>le_self_add.trans le_self_add))

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaLag
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaLag.actual
