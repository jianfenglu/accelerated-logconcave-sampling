import ColdStartV13.V0106RetainedNativePreNoiseCost
import ColdStartV13.V0106LocalPrice
import ColdStartV13.VisitEdropCombinedClockBill
import ColdStartV13.VisitEdropClockBillFinite
import ColdStartV13.VisitEdropInitialRootComparison
import ColdStartV13.StandardAxiomAudit

/-! Anchor the sharpened one-step argument in the exact signed compact Q.
The root approximation, the local score and the lag share *one* proved
clock price. The old KL is finite on almost all genuine histories. -/
namespace ColdStartV13.V0106PreNoiseBill
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitScheduledDriver ColdStartV13.VisitController
open ColdStartV13.VisitEdropInitialPaidSignedQ ColdStartV13.VisitImpulseClockEstimates
open ColdStartV13.VisitGaussianSupply ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitImpulseNativeRootAvLog ColdStartV13.OuterTableColumns
open ColdStartV13.KineticLengthHistoryLaw ColdStartV13.RandomLengthDisintegration
open ColdStartV13.ComparisonEntropySchedule ColdStartV13.KineticActualHistoryAveraging
open ColdStartV13.ModerateInitializationEntropy
open ColdStartV13.GibbsCurvature ColdStartV13.HeatTail ColdStartV13.V0106NativeSourceEntropy
open scoped ENNReal
noncomputable section

theorem actual : ∃ A₀ : ℕ, ∀ {d h : ℕ} (C : Data d), A₀ ≤ C.A → h+1=C.H → h≤C.k →
    ∀ {ξ : ℝ}, 0<ξ → ∀ (history : ℕ→ℝ×ℝ) (j _time step : ℕ),
    letI : IsProbabilityMeasure (ref C) := prior_probability C
    let ν := gibbs (J (scaledPotential C.U C.a))
    let Λ := phaseLaw C.frame h ξ history (j+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (j+1)).1
    let k := pastLengths (j+1) history
    let old := sourcePhaseEntropy C.frame h ξ (j+1) ν k
    let next := fun s => preNoiseEntropy C.frame h ξ (ref C) (j+1) (k,s)
    old≠⊤ →
    (∫ s,(next s).toReal ∂lengthScalarLaw)-old.toReal ≤
      (∫ s,∫ p,VisitEdropInitialCompactSigned.value (h:=h) C.frame Λ (s,p)
        ∂bracketMeasure C.L ∂lengthScalarLaw)+
      (clockPrice C*ENNReal.ofReal (Real.sqrt C.a)*budget C step Λ ν 0).toReal := by
  obtain ⟨A₁,H₁⟩ := VisitEdropCombinedClockBill.actual
  obtain ⟨A₂,H₂⟩ := V0106LocalPrice.local_rate_le
  refine ⟨max A₁ A₂,?_⟩
  intro d h C hA hH hh ξ hξ history j time step ν Λ k old next hOld
  let : IsProbabilityMeasure (ref C) := prior_probability C
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (j+1)).1
  let : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (gibbs (J (scaledPotential C.U C.a)))
    rw [← physical_heat_target C]
    exact HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  let i : Root C.p := ⟨firstRoot C.p,by
    unfold rootIndices
    exact List.mem_filter.mpr ⟨by simp,decide_eq_true (firstRoot_interior C.p1)⟩⟩
  let a₀ : Fin (C.H-1) := ⟨0,by have := C.k16; unfold Data.H; omega⟩
  let a : Prefix C.p C.H := ⟨a₀,Fin.elim0⟩
  let u : C.ClockChoice := fun _ _=>⟨0,by constructor <;> norm_num⟩
  have hν : klDiv Λ (ν.prod (stdGaussian (Space d))) ≠ ⊤ := by
    change klDiv (pastKernel _ _ _ _ _) _ ≠ ⊤ at hOld
    rwa [pastKernel_eq_frozenPhase] at hOld
  let W := clockPrice C*ENNReal.ofReal (Real.sqrt C.a)*budget C step Λ ν 0
  let E := VisitEdropCombinedClockBill.rootError (h:=h) C h ξ history j step time
  have hW : W≠⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (VisitEdropClockBillFinite.price_finite C) ENNReal.ofReal_ne_top)
    (VisitEdropClockBillFinite.budget_finite C step Λ ν 0 (by simp) hν)
  have hb := H₁ (h:=h) C ((le_max_left _ _).trans hA) hH i a u h hξ history j step time ν 0 hν
  obtain ⟨hE,_hS,hL,hParts⟩ := VisitEdropClockBillFinite.real_parts hW hb
  have hl := H₂ C ((le_max_right _ _).trans hA) Λ (phaseLaw_hasMoment C.frame h ξ history (j+1)).2
    ν hν step hL
  have hRoot := VisitEdropCombinedClockBill.root_averaged (h:=h) C hH ξ history j step time hE
  rw [addressed_length_law] at hRoot
  have hPre := (retained_native_preNoise_cost C hH hh ξ history j time step hOld).2.2
  change E.toReal+_+_≤W.toReal at hParts
  change _ ≤ _+W.toReal
  linarith only [hPre,hRoot,hl,hParts]

end
end ColdStartV13.V0106PreNoiseBill

#assert_standard_axioms ColdStartV13.V0106PreNoiseBill.actual

#print axioms ColdStartV13.V0106PreNoiseBill.actual
