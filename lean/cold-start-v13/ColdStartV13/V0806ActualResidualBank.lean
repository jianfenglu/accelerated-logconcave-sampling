import ColdStartV13.V0806ResidualSlice
import ColdStartV13.VisitCoefficientOriginalOmegaBank
import ColdStartV13.VisitStackAuxiliaryFixedLengthOriginalErrors
import ColdStartV13.VisitTerminalAllMarkShifted

/-! Direct same-array residual accounting for every branch and for all
continuous initial times. Both components of the initial lag are included
together. A signed subpath is selected by the actual physical labels, not
by adding another sampled law. -/
namespace ColdStartV13.V0806ActualResidualBank
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitCoefficientOriginalOmegaBank (field)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy deltaEnergy)
open ColdStartV13.VisitCoefficientLocalEndpoint (energy)
open ColdStartV13.VisitCoefficientLocalBarePoint (Field)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOriginalErrors (rootPay deltaPay localPay)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (wide)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitCoefficientPhysicalPath (retained full)
open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open ColdStartV13.VisitCoefficientInitialNativePrice (bareScore)
open ColdStartV13.VisitCoefficientInitialEndpoint (scoreN)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitTerminalNativeTail (Choice phaseEnergy Kex)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitTerminalAllMarkOmega (budget charge)
open scoped ENNReal BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "A" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d

theorem at_precision (C : Data d) (height : C.H=h+1) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (rows : Finset (N C.p h)) (flag : N C.p h→Bool) (s : ℝ) {p : ℝ} (hp : 10≤p) :
    let sel := fun w : N C.p h=>(⟨root C w,branch C height w,flag w⟩ : Choice C)
    cost C height t u Λ ζ rows flag s p≤phaseEnergy C t u Λ ζ sel s p := by
  intro sel
  exact raw_at_precision C height ht u Λ ζ rows flag s hp

theorem actual :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
      ∀ (step : ℕ) {t : ℝ},t∈Icc (0:ℝ) (1/2) →
      ∀ (u : C.ClockChoice) (Λ : Measure ((Space d)×(Space d))) [IsProbabilityMeasure Λ]
        (ν : Measure (Space d)) [IsProbabilityMeasure ν],
        klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ → ∀ (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H),
      let h := C.H-1
      ∀ (height : C.H=h+1) (rows : Finset (N C.p h)) (flag : N C.p h→Bool),
      (∫⁻s,∫⁻p,cost C height t u Λ ζ rows flag s (max 10 p)
        ∂bracketMeasure C.L ∂survivalMeasure d step)≤charge C.q*ENNReal.ofReal C.a*budget C step Λ ν Ipos ∧
      ∀ {s p : ℝ}, s∈Icc (0:ℝ) (1/16) → 10≤p → p≤endPoint C.L+6 →
        cost C height t u Λ ζ rows flag s p ≤ ENNReal.ofReal ((C.q⁻¹)^567)*(1+Kex Λ ν) := by
  obtain ⟨A₀,hA⟩ := VisitCoefficientOriginalOmegaBank.actual
  obtain ⟨B₀,hB⟩ := VisitTerminalAllMarkShifted.uniform
  refine ⟨max A₀ B₀,?_⟩
  intro d C hMin step t ht u Λ iΛ ν iν hKL Ipos ζ h height rows flag
  let sel := fun w : N C.p h=>(⟨root C w,branch C height w,flag w⟩ : Choice C)
  have hp (s p : ℝ) (hp : 10≤p) : cost C height t u Λ ζ rows flag s p≤phaseEnergy C t u Λ ζ sel s p :=
    at_precision C height ht u Λ ζ rows flag s hp
  constructor
  · refine (lintegral_mono (fun s=>lintegral_mono (fun p=>hp s (max 10 p) (le_max_left _ _)))).trans ?_
    have h := hA C ((le_max_left A₀ B₀).trans hMin) step ht u Λ ν hKL Ipos ζ flag
    have he (s p : ℝ) : phaseEnergy C t u Λ ζ sel s p =
        (∫⁻ x,scoreEnergy C t Λ ζ s x p ∂Λ.fst)+(∫⁻ x,deltaEnergy C t Λ ζ s x p ∂Λ.fst)+
        ∑w,∑j:Fin 3,∫⁻ x,energy C u (root C w) (branch C height w) (flag w) (field j) Λ ζ 1 s x p ∂Λ.fst := by
      unfold phaseEnergy VisitTerminalNativeTail.actualInitial VisitTerminalNativeTail.actualLocal
      congr 1
      apply Finset.sum_congr rfl
      intro w _
      rw [Fin.sum_univ_three]
      rfl
    simp_rw [he]
    exact h
  · intro s p hs hq hTop
    have hc : (Fintype.card (N C.p h):ℝ)≤Fintype.card (Option (N C.p h)) := by
      exact_mod_cast Fintype.card_le_of_injective (Option.some : N C.p h→Option (N C.p h))
        (fun _ _ h'=>Option.some.inj h')
    exact (hp s p hq).trans (hB C ((le_max_right A₀ B₀).trans hMin) u Λ ν hKL ζ sel
      (hc.trans (VisitTerminalRoughLagCard.actual C).2.1) hs ht hq hTop)

#print axioms initial_eq
#print axioms at_precision
#print axioms actual
end
end ColdStartV13.V0806ActualResidualBank

#assert_standard_axioms ColdStartV13.V0806ActualResidualBank.actual
