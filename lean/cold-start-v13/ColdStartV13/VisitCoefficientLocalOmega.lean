import ColdStartV13.VisitCoefficientLocalEndpoint
import ColdStartV13.VisitCoefficientLocalPolynomial
import ColdStartV13.VisitCoefficientOmegaResidual
import ColdStartV13.VisitCoefficientInitialEndpoint
import ColdStartV13.VisitTerminalMaterialENN
import ColdStartV13.VisitCoefficientZeroMatrix
import ColdStartV13.VisitCoefficientTableSelection
import ColdStartV13.VisitCoefficientPrecisionCeiling
import ColdStartV13.VisitCoefficientScaledPricing
namespace ColdStartV13.VisitCoefficientLocalOmega
open Finset Set MeasureTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientSourceAddresses ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientCanonicalSkew
open ColdStartV13.VisitCoefficientConcreteMatrices ColdStartV13.VisitCoefficientFreshAxisPrice
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientJointFramePrice ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.ClockPhysicalAxisIntegralPrice ColdStartV13.VisitTerminalSourceTable
open ColdStartV13.ClockActualAxisWeightedWitness ColdStartV13.VisitCoefficientNativeSpeeds
open ColdStartV13.VisitShift ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.OuterTableColumns
open ColdStartV13.VisitCoefficientConcreteInitial ColdStartV13.VisitCoefficientInitialMaterial
open ColdStartV13.VisitCoefficientSliceBudget ColdStartV13.ClockActualHistoryMeanPrice
open ColdStartV13.VisitCoefficientScheduledMaterial ColdStartV13.VisitCoefficientNativeLawCost
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientNativeChartData
open ColdStartV13.VisitCoefficientScoreMotion
open ColdStartV13.VisitCoefficientFinitePricing ColdStartV13.VisitCoefficientLocalMatrixMaterial
open ColdStartV13.VisitScoreBlockCoordinates ColdStartV13.VisitScheduledPhysicalScore
open ColdStartV13.VisitCoefficientOrbitMatrix ColdStartV13.ClockActualFittedWeightedBanks
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitInverseScoreBanks
open ColdStartV13.VisitScheduledInverseScore ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientNativeTwoFields
open scoped ENNReal
noncomputable section
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientTableSelection ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.VisitCoefficientPrecisionCeiling
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Option Bool×Fin d)

open ColdStartV13.VisitCoefficientLocalNativePrice ColdStartV13.VisitCoefficientInitialEndpoint
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitTerminalPhysicalPath
open ColdStartV13.VisitTerminalCharts ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.VisitCoefficientLieDivergence
open InformationTheory ProbabilityTheory

open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.VisitLengthDensity
open ColdStartV13.VisitCoefficientOrderedCharge ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientLocalPolynomial ColdStartV13.VisitPrecisionAverage ColdStartV13.ClockSurvivalTablePrice

theorem localCharge_meas (C : Data d) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (j : Fin (size C.p C.H)) :
    Measurable (fun a : (ℝ×X)×ℝ=>∫⁻ θ in Ioo (0:ℝ) 1,billRows C t u (Λ.condKernel a.1.2) a.1.2
      (localChart ζ j θ) (clip (1/16) a.1.1) (max 10 a.2)) := by
  have hm := local_meas C ht u Λ (fun w : ((ℝ×X)×ℝ)×ℝ=>w.1.1.2) ((measurable_snd.comp measurable_fst).comp measurable_fst)
    ζ j (fun w=>w.1.1.1) Prod.snd (fun w=>w.1.2) ((measurable_fst.comp measurable_fst).comp measurable_fst)
    measurable_snd (measurable_snd.comp measurable_fst)
  exact hm.lintegral_prod_right' (ν:=volume.restrict (Ioo (0:ℝ) 1))

theorem actual (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H)
    (i : Root C.p) (a : Prefix C.p C.H) (term : Bool) (f : Field) :
    let E := VisitCoefficientLocalEndpoint.energy C u i a term f Λ ζ
    avg C step Λ (E 1) ≤2*avg C step Λ (E 0)+
      (4*ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a))*bill C step Λ ν Ipos := by
  intro E
  let j := nodeSlot C i a
  let P := ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a)
  let : SFinite (bracketMeasure (C.L:ℝ)) := by unfold bracketMeasure;infer_instance
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_right (local_charge_ordered C step ht u Λ ν hKL Ipos ζ j) (4*P)))
  apply affine _ _ _ _ _ _ (localCharge_meas C ht u Λ ζ j) (4*P)
  have hs₀ : ∀ᵐ s ∂ClockSurvivalTablePrice.survivalMeasure d step,s∈Ioc (0:ℝ) (1/16) := by
    have hh : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),s∈Ioc (0:ℝ) (1/16) :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun _ h=>⟨h.1,h.2.le⟩)
    exact (withDensity_absolutelyContinuous _ _).ae_le hh
  filter_upwards [hs₀] with s hs
  filter_upwards [fibre_finite Λ ν hKL] with x hx
  filter_upwards [supportP C] with p hp
  simp only [max_eq_right hp.1.le]
  have hh := VisitCoefficientLocalEndpoint.actual C ht u Λ x hx i a term f ζ hs hp.1.le
  apply hh.trans
  apply add_le_add le_rfl
  rw [mul_assoc,restrict_Ioo_eq_restrict_Ioc,←lintegral_const_mul' P _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (lintegral_mono (fun θ=>mul_le_mul_left
    (VisitCoefficientLocalPolynomial.ceiling C (by linarith [hp.2]) ⟨hs.1.le,hs.2⟩ f) _)) _
end
end ColdStartV13.VisitCoefficientLocalOmega
#print axioms ColdStartV13.VisitCoefficientLocalOmega.actual
