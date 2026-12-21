import ColdStartV13.VisitCoefficientInitialEndpoint
import ColdStartV13.VisitCoefficientInitialPricePolynomial
import ColdStartV13.VisitCoefficientOmegaResidual
import ColdStartV13.VisitTerminalMaterialENN
import ColdStartV13.VisitTerminalPhysicalPath
import ColdStartV13.VisitCoefficientZeroMatrix
namespace ColdStartV13.VisitCoefficientInitialOmega
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitCoefficientInitialMaterial
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientSourceAddresses
open ColdStartV13.VisitCoefficientInitialBareRows ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitInitialFibreMarkedEnergy ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitInitialSupportedOutput ColdStartV13.VisitInitialLagMarkedEnergy
open ColdStartV13.VisitInitialSupportedLag ColdStartV13.VisitCoefficientScheduledMaterial
open ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature ColdStartV13.VisitCoefficients
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientJointFramePrice ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.OuterTableColumns ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientInitialBareMotion
open ColdStartV13.VisitCoefficientWeightedTable ColdStartV13.VisitCoefficientTableSelection
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.VisitCoefficientSliceBudget
open ColdStartV13.VisitTerminalSourceTable
open scoped ENNReal ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

open ColdStartV13.VisitCoefficientFinitePricing ColdStartV13.VisitCoefficientBlockExtraction

open ColdStartV13.VisitCoefficientInitialNativePrice ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientLieDivergence
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitTerminalCharts
open InformationTheory ProbabilityTheory

open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitCoefficientInitialPricePolynomial
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitLengthDensity

theorem absorb (C : Data d) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (K : ℝ≥0∞)
    (hK : K≤ENNReal.ofReal (poly C*C.a)) (g : ℝ→ℝ≥0∞) :
    ENNReal.ofReal (4*s)*(∫⁻ r in Ioc (0:ℝ) s,K*g r)≤ENNReal.ofReal (poly C*C.a)*(∫⁻ r in Ioo (0:ℝ) s,g r) := by
  rw [restrict_Ioo_eq_restrict_Ioc]
  have h₀ : ENNReal.ofReal (4*s)≤1 := by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal (by linarith [hs.2])
  apply le_trans ((mul_le_mul_left h₀ _).trans_eq (one_mul _))
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (fun r=>mul_le_mul_left hK (g r))

def scoreEnergy (C : Data d) (t : ℝ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (s : ℝ) (x : X) (p : ℝ) :=
  energyAt (Λ.condKernel x) (gain p) (full (gain p) (retained C.p C.H ζ s)) (bareScore C t x) (scoreN C t x)

def deltaEnergy (C : Data d) (t : ℝ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (s : ℝ) (x : X) (p : ℝ) :=
  energyAt (Λ.condKernel x) (gain p) (full (gain p) (retained C.p C.H ζ s)) (bareDelta C t x) (fun _ _=>0)

theorem score (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) :
    avg C step Λ (scoreEnergy C t Λ ζ)≤2*avg C step Λ (fun _=>scoreEnergy C t Λ ζ 0)+
      ENNReal.ofReal (poly C*C.a)*(ENNReal.ofReal hi*bill C step Λ ν Ipos) := by
  apply VisitCoefficientOmegaResidual.initial C step ht u Λ ν hKL Ipos ζ
  intro s hs x hx p hp
  have h := VisitCoefficientInitialEndpoint.score C ht u Λ x hx ζ hs hp.1.le
  exact h.trans (add_le_add le_rfl (absorb C hs _ (score_le C (by linarith [hp.2])) _))

theorem delta (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) :
    avg C step Λ (deltaEnergy C t Λ ζ)≤2*avg C step Λ (fun _=>deltaEnergy C t Λ ζ 0)+
      ENNReal.ofReal (poly C*C.a)*(ENNReal.ofReal hi*bill C step Λ ν Ipos) := by
  apply VisitCoefficientOmegaResidual.initial C step ht u Λ ν hKL Ipos ζ
  intro s hs x hx p hp
  have h := VisitCoefficientInitialEndpoint.delta C ht u Λ x hx ζ hs hp.1.le
  exact h.trans (add_le_add le_rfl (absorb C hs _ (delta_le C) _))
end
end ColdStartV13.VisitCoefficientInitialOmega
#print axioms ColdStartV13.VisitCoefficientInitialOmega.score
#print axioms ColdStartV13.VisitCoefficientInitialOmega.delta
