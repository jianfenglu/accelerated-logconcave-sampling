import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw
import ColdStartV13.VisitStackAuxiliaryFixedLengthMarks
import ColdStartV13.VisitStackAuxiliaryBPActualRootContinuous

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthViewEnergy
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.ComparisonTableTree (radius_bounds)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide_integral)
open ColdStartV13.VisitTerminalActualUpperLaw (pack equiv)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitCoefficientLocalEndpoint (energy)
open ColdStartV13.VisitCoefficientLocalNativeLag (Matches)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy)
open ColdStartV13.VisitCoefficientInitialEndpoint (energyAt)
open ColdStartV13.VisitCoefficientPhysicalPath (localRetained retained)
open ColdStartV13.VisitCoefficientRetainedRows (nodeSlot)
open scoped ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- Literal pull of the coefficient-one local lag under the wide-to-chart
push on the entire actual survival-length range, including lengths not
realizable as a sampled midpoint. -/
theorem local_energy (C : Data d) (H : C.H=h+1) (hh : h≤C.k)
    (w : N C.p h) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (g₁ g₂ : ℝ) (θ : X→B≃ᵐB)
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : Continuous E) (hI : Continuous E.symm)
    (J : X→ℝ) (hJ : ContDiff ℝ 2 J) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let i := root C w
    let a := branch C H w
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    Matches C hr.1 hr.2 false (u i a) θ →
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    let W := VisitStackAuxiliaryBPActualRowView.localView C w g₁ g₂ E θ false (rel J k b)
    (∫⁻ v,ENNReal.ofReal (‖W (pack v)‖^2) ∂observed Λ ζ s p H E)=
      ∫⁻ x,energy C u i a false .lag Λ ζ 1 s x p ∂Λ.fst := by
  intro i a hr hθ b W
  have hW : Continuous W := VisitStackAuxiliaryBPActualLocalContinuous.actual C hh w g₁ g₂ E hI
    θ (u i a) J hJ k hk hkP b hθ
  let G := fun v : State d (M C.p h)=>ENNReal.ofReal (‖W (pack v)‖^2)
  have hG : Measurable G := ((hW.comp (equiv d _).continuous).norm.pow 2).measurable.ennreal_ofReal
  change (∫⁻ v,G v ∂observed Λ ζ s p H E)=_
  rw [wide_integral Λ ζ s p H E hE.measurable G hG]
  have he : localRetained ζ (nodeSlot C i a) s 1=retained C.p C.H ζ s := by
    funext j
    simp only [localRetained,one_mul,ite_self]
  simp only [energy,energyAt,he]
  have hm := VisitStackAuxiliaryFixedLengthLocalMark.actual C H w u false Λ J (hJ.of_le (by norm_num))
    ζ hs hp g₁ g₂ θ E k hk hkP hLaw hθ
  apply lintegral_congr_ae
  filter_upwards [hm] with x hx
  exact lintegral_congr (fun y=>congrArg ENNReal.ofReal (hx y))

/-- Same exact push for the initial hatted mark on the original chosen
phase, the original root clock t, and the same observed chart. -/
theorem root_energy (C : Data d) (H : C.H=h+1)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (θ : X→X≃ᵐX) (hθ : VisitCoefficientInitialNativeLag.Matches C t θ)
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : Continuous E) (hI : Continuous E.symm)
    (J : X→ℝ) (hJ : ContDiff ℝ 2 J) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    let W := VisitStackAuxiliaryBPActualRootView.rootView C t E θ (rel J k b)
    (∫⁻ v,ENNReal.ofReal (‖W (pack v)‖^2) ∂observed Λ ζ s p H E)=
      ∫⁻ x,scoreEnergy C t Λ ζ s x p ∂Λ.fst := by
  intro b W
  have hW : Continuous W := VisitStackAuxiliaryBPActualRootContinuous.actual C ht E hI θ hθ J hJ k hk hkP b
  let G := fun v : State d (M C.p h)=>ENNReal.ofReal (‖W (pack v)‖^2)
  have hG : Measurable G := ((hW.comp (equiv d _).continuous).norm.pow 2).measurable.ennreal_ofReal
  change (∫⁻ v,G v ∂observed Λ ζ s p H E)=_
  rw [wide_integral Λ ζ s p H E hE.measurable G hG]
  have hm := VisitStackAuxiliaryFixedLengthRootMark.actual C H Λ J (hJ.of_le (by norm_num))
    ζ hs hp ht θ hθ E k hk hkP hLaw
  apply lintegral_congr_ae
  filter_upwards [hm] with x hx
  exact lintegral_congr (fun y=>congrArg ENNReal.ofReal (hx y))

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthViewEnergy
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthViewEnergy.local_energy
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthViewEnergy.root_energy
