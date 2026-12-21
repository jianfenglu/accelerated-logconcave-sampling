import ColdStartV13.V0806PhysicalLocalObserved
import ColdStartV13.V0806ActualResidualBank
import ColdStartV13.VisitStackAuxiliaryFixedLengthViewEnergy

namespace ColdStartV13.V0806SelectedOutputBank
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitStackAuxiliaryBPActualRootView (rootView)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy deltaEnergy)
open ColdStartV13.VisitCoefficientLocalEndpoint (energy)
open ColdStartV13.VisitCoefficientLocalBarePoint (Field)
open ColdStartV13.VisitTerminalNativeTail (Choice phaseEnergy actualLocal Kex)
open ColdStartV13.VisitTerminalAllMarkOmega (budget charge)
open ColdStartV13.ComparisonTableTree (radius_bounds)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitCoefficientOriginalOmegaBank (field)
open scoped BigOperators ENNReal ContDiff
noncomputable section
variable {d h:ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "S" C:max => State d (M (Data.p C) h)

/-- No errors outside the selected path are required in the marked
bank. The original root is shared with every local output; flags choose
the endpoint-gain or zero-gain fibre without restricting the clock. -/
def bank (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (t g₁ g₂ : ℝ) (θ₀ : X→X≃ᵐX)
    (θ : N C.p h→X→B≃ᵐB) (E : S C≃S C) (J : X→ℝ) (k : ℝ→Joint X→ℝ)
    (rows : Finset (N C.p h)) (flag : N C.p h→Bool) (s p : ℝ) :=
  let c := column (H ▸ ζ : Reduction C.p (h+1)) s p
  let f := rel J (k p) c
  let m := rootView C t E θ₀ f
  ∫⁻z,ENNReal.ofReal (‖m (pack z)‖^2)+
    ∑w∈rows,V0806SignedLocalObserved.cost C w g₁ g₂ (VisitLocalLagTableEnergy.gain (flag w) C.q) 0 E
      (θ w) f z ∂observed Λ ζ s p H E

theorem at_precision (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (u : C.ClockChoice) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (g₁ g₂ : ℝ)
    (θ₀ : X→X≃ᵐX) (h₀ : VisitCoefficientInitialNativeLag.Matches C t θ₀)
    (θ : N C.p h→X→B≃ᵐB) (E : S C≃S C) (hE : Continuous E) (hI : Continuous E.symm)
    (J : X→ℝ) (hJ : ContDiff ℝ 2 J) (k : ℝ→Joint X→ℝ) (rows : Finset (N C.p h)) (flag : N C.p h→Bool)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (hk : ContDiff ℝ 2 (k p)) (hkP : ∀z,0<k p z)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p)) :
    (∀w∈rows,let i := root C w
              let a := branch C H w
              let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
              VisitCoefficientLocalNativeLag.Matches C hr.1 hr.2 (flag w) (u i a) (θ w)) →
    bank C H Λ ζ t g₁ g₂ θ₀ θ E J k rows flag s p=
      (∫⁻x,scoreEnergy C t Λ ζ s x p ∂Λ.fst)+
      ∑w∈rows,∫⁻x,energy C u (root C w) (branch C H w) (flag w) .lag Λ ζ 1 s x p ∂Λ.fst := by
  intro hθ
  let c := column (H ▸ ζ : Reduction C.p (h+1)) s p
  let f := rel J (k p) c
  let m := fun w=>V0806SignedLocalObserved.cost C w g₁ g₂ (VisitLocalLagTableEnergy.gain (flag w) C.q) 0 E (θ w) f
  let r := fun z=>ENNReal.ofReal (‖rootView C t E θ₀ f (pack z)‖^2)
  let law := observed Λ ζ s p H E
  have hm (w) (hw : w∈rows) := V0806SignedLocalObserved.physical C H w Λ ζ hs hp g₁ g₂ u (flag w) (θ w) E
    hE hI J hJ (k p) hk hkP hLaw (hθ w hw)
  have hm' : Measurable (fun z=>∑w∈rows,m w z) := Finset.measurable_sum rows (fun w hw=>(hm w hw).1)
  change (∫⁻z,r z+∑w∈rows,m w z ∂law)=_
  rw [lintegral_add_right (μ:=law) r hm',lintegral_finsetSum rows (f:=m) (fun w hw=>(hm w hw).1)]
  exact congrArg₂ (·+·) (VisitStackAuxiliaryFixedLengthViewEnergy.root_energy C H Λ ζ hs hp ht θ₀ h₀ E
    hE hI J hJ (k p) hk hkP hLaw) (Finset.sum_congr rfl (fun w hw=>(hm w hw).2))

theorem actual :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A→∀(step : ℕ) {t : ℝ},t∈Icc (0:ℝ) (1/2)→
    ∀(u : C.ClockChoice) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
      (ν : Measure (Space d)) [IsProbabilityMeasure ν],klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤→
    ∀(Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H),
    let h := C.H-1
    ∀(H : C.H=h+1) (g₁ g₂ : ℝ) (θ₀ : Space d→Space d≃ᵐSpace d),
    VisitCoefficientInitialNativeLag.Matches C t θ₀→
    ∀(θ : N C.p h→Space d→(Space d×Space d)≃ᵐ(Space d×Space d))
      (E : State d (M C.p h)≃State d (M C.p h)),Continuous E→Continuous E.symm→
    ∀(J : Space d→ℝ),ContDiff ℝ 2 J→∀(k : ℝ→Joint (Space d)→ℝ),
      (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
        (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p))→
    ∀(rows : Finset (N C.p h)) (flag : N C.p h→Bool),
      (∀w∈rows,let i := root C w
                let a := branch C H w
                let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
                VisitCoefficientLocalNativeLag.Matches C hr.1 hr.2 (flag w) (u i a) (θ w)) →
    let b := bank C H Λ ζ t g₁ g₂ θ₀ θ E J k rows flag
    (∫⁻s,∫⁻p,b s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
      charge C.q*ENNReal.ofReal C.a*budget C step Λ ν Ipos ∧
    ∀{s p : ℝ},s∈Icc (0:ℝ) (1/16)→10≤p→p≤endPoint C.L+6→
      b s p≤ENNReal.ofReal ((C.q⁻¹)^567)*(1+Kex Λ ν) := by
  obtain ⟨A₀,hA⟩ := VisitCoefficientOriginalOmegaBank.actual
  obtain ⟨B₀,hB⟩ := VisitTerminalAllMarkShifted.uniform
  refine ⟨max A₀ B₀,?_⟩
  intro d C hMin step t ht u Λ iΛ ν iν hKL Ipos ζ h H g₁ g₂ θ₀ h₀ θ E hE hI J hJ k hk rows flag hθ b
  let sel := fun w : N C.p h=>(⟨root C w,branch C H w,flag w⟩ : Choice C)
  let l := fun s p (w : N C.p h) (f : Field)=>actualLocal C u Λ (sel w) ζ s p f
  have hUpper {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) : b s p≤phaseEnergy C t u Λ ζ sel s p := by
    have he := at_precision C H Λ ζ u ht g₁ g₂ θ₀ h₀ θ E hE hI J hJ k rows flag hs hp (hk p hp).1
      (hk p hp).2.1 (hk p hp).2.2 hθ
    change b s p=(∫⁻x,scoreEnergy C t Λ ζ s x p ∂Λ.fst)+∑w∈rows,l s p w .lag at he
    rw [he]
    change _≤(∫⁻x,scoreEnergy C t Λ ζ s x p ∂Λ.fst)+(∫⁻x,deltaEnergy C t Λ ζ s x p ∂Λ.fst)+
      ∑w,(l s p w .lag+l s p w .vel+l s p w .residual)
    apply add_le_add le_self_add
    exact (Finset.sum_le_sum (s:=rows) (fun w _=>show l s p w .lag≤
      l s p w .lag+l s p w .vel+l s p w .residual from le_self_add.trans le_self_add)).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ rows))
  constructor
  · have hb := hA C ((le_max_left A₀ B₀).trans hMin) step ht u Λ ν hKL Ipos ζ flag
    refine (lintegral_mono_ae ?_).trans hb
    filter_upwards [VisitCoefficientNativeOmegaTonelli.survival_support d step] with s hs
    apply lintegral_mono
    intro p
    have e := hUpper hs (le_max_left 10 p)
    let q := max 10 p
    have he : phaseEnergy C t u Λ ζ sel s q=
        (∫⁻x,scoreEnergy C t Λ ζ s x q ∂Λ.fst)+(∫⁻x,deltaEnergy C t Λ ζ s x q ∂Λ.fst)+
          ∑w,∑j:Fin 3,∫⁻x,energy C u (root C w) (branch C H w) (flag w) (field j) Λ ζ 1 s x q ∂Λ.fst := by
      unfold phaseEnergy VisitTerminalNativeTail.actualInitial actualLocal
      congr 1
      apply Finset.sum_congr rfl
      intro w _
      rw [Fin.sum_univ_three]
      rfl
    exact e.trans_eq he
  · intro s p hs hp hTop
    have hc : (Fintype.card (N C.p h):ℝ)≤Fintype.card (Option (N C.p h)) := by
      exact_mod_cast Fintype.card_le_of_injective (Option.some : N C.p h→Option (N C.p h))
        (fun _ _ h'=>Option.some.inj h')
    exact (hUpper hs hp).trans (hB C ((le_max_right A₀ B₀).trans hMin) u Λ ν hKL ζ sel
      (hc.trans (VisitTerminalRoughLagCard.actual C).2.1) hs ht hp hTop)

#print axioms at_precision
#print axioms actual
end
end ColdStartV13.V0806SelectedOutputBank

#assert_standard_axioms ColdStartV13.V0806SelectedOutputBank.at_precision
#assert_standard_axioms ColdStartV13.V0806SelectedOutputBank.actual
