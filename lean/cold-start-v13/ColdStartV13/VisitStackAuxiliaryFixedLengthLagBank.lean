import ColdStartV13.VisitStackAuxiliaryFixedLengthViewEnergy
import ColdStartV13.VisitTerminalAllMarkShifted

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthLagBank
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.ComparisonTableTree (radius_bounds)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitTerminalNativeTail (Choice phaseEnergy Kex actualLocal)
open ColdStartV13.VisitCoefficientLocalEndpoint (energy)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy deltaEnergy)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitStackAuxiliaryBPActualRootView (rootView)
open ColdStartV13.VisitStackAuxiliaryBPActualRowView (localView)
open ColdStartV13.VisitTerminalActualUpperLaw (pack equiv)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open scoped ENNReal ContDiff
noncomputable section
local notation "X" d:max => Space d
local notation "B" d:max => Space d×Space d

/-- Actual single observed-law price for the entire lag bank, continuous
initial clock elapsed, all physical visited local ports, and every finite
precision through p⋆+6. The simultaneous p,p+2 use follows with the
same absolute threshold. This is the unweighted mark bank, before
paying the actual radius-weighted geometry. -/
theorem actual :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (u : C.ClockChoice) (Λ : Measure ((X d)×(X d))) [IsProbabilityMeasure Λ]
        (ν : Measure (X d)) [IsProbabilityMeasure ν]
        (_hKL : klDiv Λ (ν.prod (stdGaussian (X d)))≠⊤)
        (ζ : Reduction C.p C.H) {s t p : ℝ},
      s∈Icc (0:ℝ) (1/16) → t∈Icc (0:ℝ) (1/2) → 10≤p → p≤endPoint C.L+6 →
      let h := C.H-1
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
        ∀ (J : (X d)→ℝ),ContDiff ℝ 2 J → ∀ (k : Joint (X d)→ℝ),ContDiff ℝ 2 k →
          (∀v,0<k v) →
          (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
            (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (X d))) k →
      let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
      let m₀ := rootView C t E θ₀ (rel J k b)
      let m := fun w=>localView C w g₁ g₂ E (θ w) false (rel J k b)
      (∫⁻ v,ENNReal.ofReal (‖m₀ (pack v)‖^2)+
        ∑w,ENNReal.ofReal (‖m w (pack v)‖^2) ∂observed Λ ζ s p H E)≤
          ENNReal.ofReal ((C.q⁻¹)^567)*(1+Kex Λ ν) := by
  obtain ⟨Amin,hAmin⟩ := VisitTerminalAllMarkShifted.uniform
  refine ⟨Amin,?_⟩
  intro d C hA u Λ _ ν _ hKL ζ s t p hs ht hp hpMax h H E hE hI g₁ g₂ θ₀ hθ₀ θ hθ J hJ k hk hkP hLaw b m₀ m
  have hh : h≤C.k := by dsimp [h,Data.H];omega
  let a := fun w : N C.p h=>(⟨root C w,branch C H w,false⟩ : Choice C)
  have hc : (Fintype.card (N C.p h):ℝ)≤Fintype.card (Option (N C.p h)) := by
    exact_mod_cast Fintype.card_le_of_injective (Option.some : N C.p h→Option (N C.p h))
      (fun _ _ H₀=>Option.some.inj H₀)
  have hm (w : N C.p h) : Continuous (m w) :=
    VisitStackAuxiliaryBPActualLocalContinuous.actual C hh w g₁ g₂ E hI (θ w)
      (u (root C w) (branch C H w)) J hJ k hk hkP b (hθ w)
  let f := fun w (v : State d (M C.p h))=>ENNReal.ofReal (‖m w (pack v)‖^2)
  have hf (w) : Measurable (f w) := (((hm w).comp (equiv d _).continuous).norm.pow 2).measurable.ennreal_ofReal
  let f₀ := fun v : State d (M C.p h)=>ENNReal.ofReal (‖m₀ (pack v)‖^2)
  let P := observed Λ ζ s p H E
  change (∫⁻ v,f₀ v+∑w,f w v ∂P)≤_
  have hmSum : Measurable (fun v : State d (M C.p h)=>∑w,f w v) :=
    Finset.measurable_sum (Finset.univ : Finset (N C.p h)) (fun w _=>hf w)
  rw [lintegral_add_right (μ:=P) f₀ hmSum,
    lintegral_finsetSum (Finset.univ : Finset (N C.p h)) (f:=f) (fun w _=>hf w)]
  have hRoot := VisitStackAuxiliaryFixedLengthViewEnergy.root_energy C H Λ ζ hs hp ht θ₀ hθ₀
    E hE hI J hJ k hk hkP hLaw
  change (∫⁻ v,f₀ v ∂P)=∫⁻ x,scoreEnergy C t Λ ζ s x p ∂Λ.fst at hRoot
  have hLocal (w : N C.p h) :
      (∫⁻ v,f w v ∂P)=actualLocal C u Λ (a w) ζ s p .lag :=
    VisitStackAuxiliaryFixedLengthViewEnergy.local_energy C H hh w u Λ ζ hs hp g₁ g₂ (θ w)
      E hE hI J hJ k hk hkP hLaw (hθ w)
  rw [hRoot]
  simp_rw [hLocal]
  have hUpper := hAmin C hA u Λ ν hKL ζ a (hc.trans (VisitTerminalRoughLagCard.actual C).2.1) hs ht hp hpMax
  apply le_trans _ hUpper
  change _≤(∫⁻ x,scoreEnergy C t Λ ζ s x p ∂Λ.fst)+
    (∫⁻ x,deltaEnergy C t Λ ζ s x p ∂Λ.fst)+
      ∑w,(actualLocal C u Λ (a w) ζ s p .lag+actualLocal C u Λ (a w) ζ s p .vel+
        actualLocal C u Λ (a w) ζ s p .residual)
  exact add_le_add le_self_add (Finset.sum_le_sum (fun w _=>le_self_add.trans le_self_add))

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthLagBank
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthLagBank.actual
