import ColdStartV13.VisitStackAuxiliaryFixedLengthViewEnergy

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthBankIdentity
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.ComparisonTableTree (radius_bounds)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitCoefficientLocalEndpoint (energy)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy)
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

/-- Exact integrated identity of the entire original filtered lag
bank on a single selected same-law observed chart. -/
theorem actual {d h : ℕ} (C : Data d) (H : C.H=h+1) (hh : h≤C.k)
    (u : C.ClockChoice) (Λ : Measure ((X d)×(X d))) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) {s t p : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p)
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : Continuous E) (hI : Continuous E.symm)
    (g₁ g₂ : ℝ) (θ₀ : (X d)→(X d)≃ᵐ(X d))
    (hθ₀ : VisitCoefficientInitialNativeLag.Matches C t θ₀)
    (θ : N C.p h→(X d)→(B d)≃ᵐ(B d))
    (hθ : ∀ w,let i := root C w
      let a := branch C H w
      let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
      VisitCoefficientLocalNativeLag.Matches C hr.1 hr.2 false (u i a) (θ w))
    (J : (X d)→ℝ) (hJ : ContDiff ℝ 2 J) (k : Joint (X d)→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (X d))) k) :
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    let m₀ := rootView C t E θ₀ (rel J k b)
    let m := fun w=>localView C w g₁ g₂ E (θ w) false (rel J k b)
    (∫⁻ v,ENNReal.ofReal (‖m₀ (pack v)‖^2)+
      ∑w,ENNReal.ofReal (‖m w (pack v)‖^2) ∂observed Λ ζ s p H E)=
        (∫⁻ x,scoreEnergy C t Λ ζ s x p ∂Λ.fst)+
        ∑w,∫⁻ x,energy C u (root C w) (branch C H w) false .lag Λ ζ 1 s x p ∂Λ.fst := by
  intro b m₀ m
  have hm (w : N C.p h) : Continuous (m w) :=
    VisitStackAuxiliaryBPActualLocalContinuous.actual C hh w g₁ g₂ E hI (θ w)
      (u (root C w) (branch C H w)) J hJ k hk hkP b (hθ w)
  let f := fun w (v : State d (M C.p h))=>ENNReal.ofReal (‖m w (pack v)‖^2)
  have hf (w) : Measurable (f w) := (((hm w).comp (equiv d _).continuous).norm.pow 2).measurable.ennreal_ofReal
  let f₀ := fun v : State d (M C.p h)=>ENNReal.ofReal (‖m₀ (pack v)‖^2)
  let P := observed Λ ζ s p H E
  change (∫⁻ v,f₀ v+∑w,f w v ∂P)=_
  have hmSum : Measurable (fun v : State d (M C.p h)=>∑w,f w v) :=
    Finset.measurable_sum (Finset.univ : Finset (N C.p h)) (fun w _=>hf w)
  rw [lintegral_add_right (μ:=P) f₀ hmSum,
    lintegral_finsetSum (Finset.univ : Finset (N C.p h)) (f:=f) (fun w _=>hf w)]
  have hRoot := VisitStackAuxiliaryFixedLengthViewEnergy.root_energy C H Λ ζ hs hp ht θ₀ hθ₀
    E hE hI J hJ k hk hkP hLaw
  change (∫⁻ v,f₀ v ∂P)=∫⁻ x,scoreEnergy C t Λ ζ s x p ∂Λ.fst at hRoot
  have hLocal (w : N C.p h) :
      (∫⁻ v,f w v ∂P)=∫⁻ x,energy C u (root C w) (branch C H w) false .lag Λ ζ 1 s x p ∂Λ.fst :=
    VisitStackAuxiliaryFixedLengthViewEnergy.local_energy C H hh w u Λ ζ hs hp g₁ g₂ (θ w)
      E hE hI J hJ k hk hkP hLaw (hθ w)
  rw [hRoot]
  simp_rw [hLocal]

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthBankIdentity
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthBankIdentity.actual
