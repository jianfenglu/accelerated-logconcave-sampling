import ColdStartV13.VisitTerminalGaussianPointwise
import ColdStartV13.VisitGeneralCommonBracket

namespace ColdStartV13.VisitTerminalNativeTail
open ProbabilityTheory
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
open ColdStartV13.VisitCoefficientLocalNativePrice ColdStartV13.VisitCoefficientLocalBareRetained
open ColdStartV13.VisitTerminalPhysicalBudget ColdStartV13.VisitTerminalCorrectedRow
open ColdStartV13.VisitTerminalResidual ColdStartV13.VisitCoefficientScheduledMaterial ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientTableSelection ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.VisitCoefficientPrecisionCeiling
open ColdStartV13.VisitTerminalNativeBudget ColdStartV13.VisitCoefficientWeightedTable ColdStartV13.VisitCoefficientPrecisionCeiling
open ColdStartV13.VisitCoefficientInitialNativePrice ColdStartV13.VisitCoefficientInitialBarePrice ColdStartV13.VisitTerminalSourceTable
open ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitTerminalCrudeBill ColdStartV13.VisitTerminalPhysicalPath ColdStartV13.VisitTerminalZero ColdStartV13.VisitTerminalFullRows
open ColdStartV13.VisitTerminalPhaseBudget ColdStartV13.VisitCoefficientInitialBareMotion ColdStartV13.VisitCoefficientInitialNativePrice
open ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.KineticPhaseEntropyBudget ColdStartV13.TauCetiPort InformationTheory
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitCoefficientLocalEndpoint ColdStartV13.VisitCoefficientInitialOmega
open ColdStartV13.VisitTerminalNativeOrigin ColdStartV13.VisitCoefficientScheduledBank ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitTerminalScheduled
open ColdStartV13.VisitTerminalOriginIdentification ColdStartV13.VisitSparePhysical ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitActualSpareFibreEntropy
open ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitCoefficientLocalNativePrice ColdStartV13.VisitCoefficientInitialEndpoint
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitTerminalPhysicalPath
open ColdStartV13.VisitTerminalCharts ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.VisitCoefficientLieDivergence
open InformationTheory ProbabilityTheory
open ColdStartV13.VisitCoefficientFreshRefresh ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientInitialBareRows
open ColdStartV13.VisitCoefficientZeroLaw ColdStartV13.VisitCoefficientZeroAdjoint
open ColdStartV13.VisitCoefficientLocalBareDirection
open ColdStartV13.VisitCoefficientLocalZeroFibre ColdStartV13.VisitCoefficientZeroLaw ColdStartV13.VisitCoefficientInitialZeroFibre
open ColdStartV13.VisitCoefficientInitialBareMotion ColdStartV13.VisitCoefficientInitialNativePrice
open ColdStartV13.VisitInitialLagMarkedEnergy
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Selected local rows on the actual path or tree, not another Gaussian
sample. The same row can be charged in all three native mark families. -/
structure Choice (C : Data d) where
  root : Root C.p
  address : Prefix C.p C.H
  output : Bool

def gaussianLocal (C : Data d) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (a : Choice C) (ζ : Reduction C.p C.H) (s p : ℝ) (f : VisitCoefficientLocalBarePoint.Field) : ℝ≥0∞ :=
  ∫⁻ x,∫⁻ y,∫⁻ w,∫⁻ g,
    ENNReal.ofReal (∑k, (gaussianE C u a.root a.address a.output f
     (center C.frame x a.root.val (List.ofFn a.address.2) y) w g k)^2)
    ∂stdGaussian X ∂stdGaussian X
    ∂(sourceRetainedJoint (Λ.condKernel x)
      (axis (gain p) (full (gain p) (localRetained ζ (nodeSlot C a.root a.address) s 0))) (gain p)).fst
    ∂Λ.fst

def gaussianInitialScore (C : Data d) (t : ℝ) (Λ : Measure (X×X)) : ℝ≥0∞ :=
  ∫⁻x,∫⁻z,ENNReal.ofReal (∑k,(gaussianScore C t x z k)^2) ∂stdGaussian X ∂Λ.fst

def gaussianInitialDelta (C : Data d) (t : ℝ) (Λ : Measure (X×X)) : ℝ≥0∞ :=
  ∫⁻x,∫⁻z,ENNReal.ofReal (‖mark C.frame t x z .delta‖^2) ∂stdGaussian X ∂Λ.fst

def actualLocal (C : Data d) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (a : Choice C) (ζ : Reduction C.p C.H) (s p : ℝ) (f : VisitCoefficientLocalBarePoint.Field) : ℝ≥0∞ :=
  ∫⁻x,VisitCoefficientLocalEndpoint.energy C u a.root a.address a.output f Λ ζ 1 s x p ∂Λ.fst

def actualInitial (C : Data d) (t : ℝ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (s p : ℝ) : ℝ≥0∞ :=
  (∫⁻x,scoreEnergy C t Λ ζ s x p ∂Λ.fst)+(∫⁻x,deltaEnergy C t Λ ζ s x p ∂Λ.fst)

def gaussianAll {ι : Type*} [Fintype ι] (C : Data d) (t : ℝ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (a : ι→Choice C) (s p : ℝ) : ℝ≥0∞ :=
  (gaussianInitialScore C t Λ + gaussianInitialDelta C t Λ) +
    ∑ i, (gaussianLocal C u Λ (a i) ζ s p .lag + gaussianLocal C u Λ (a i) ζ s p .vel +
      gaussianLocal C u Λ (a i) ζ s p .residual)

def phaseEnergy {ι : Type*} [Fintype ι] (C : Data d) (t : ℝ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (a : ι→Choice C) (s p : ℝ) : ℝ≥0∞ :=
  actualInitial C t Λ ζ s p +
    ∑ i, (actualLocal C u Λ (a i) ζ s p .lag + actualLocal C u Λ (a i) ζ s p .vel +
      actualLocal C u Λ (a i) ζ s p .residual)

def Kex (Λ : Measure (X×X)) (ν : Measure X) : ℝ≥0∞ :=
  ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal)

def phaseCap (C : Data d) (n : ℕ) : ℝ≥0∞ :=
  (initCap C+deltaCap C)+(n:ℝ≥0∞)*(localCap C .lag+localCap C .vel+localCap C .residual)

theorem phaseCap_ne_top (C : Data d) (n : ℕ) : phaseCap C n ≠ ⊤ := by
  unfold phaseCap
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨finiteI C, finiteD C⟩,
    ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨finiteL C .lag, finiteL C .vel⟩, finiteL C .residual⟩)⟩

/-- The five native mark contributions jointly on the original layout,
before using any quantitative fit estimate or whole-stack test. No tail
estimate for a replacement or independently chosen law is used. -/
theorem native {ι : Type*} [Fintype ι] (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p C.H) (a : ι→Choice C) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (hmax : p≤endPoint C.L+6) :
    phaseEnergy C t u Λ ζ a s p ≤
      2*gaussianAll C t u Λ ζ a s p + (4*phaseCap C (Fintype.card ι))*Kex Λ ν := by
  let k := Kex Λ ν
  have hlocal (c : Choice C) (f : VisitCoefficientLocalBarePoint.Field) :
      actualLocal C u Λ c ζ s p f≤2*gaussianLocal C u Λ c ζ s p f+4*localCap C f*k :=
    VisitTerminalGaussianPointwise.local_energy C ht u Λ ν hKL c.root c.address ζ hs hp hmax c.output f
  have hs₀ : 0≤s^2 := sq_nonneg _
  have hs₁ : s^2≤1 := by
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2), hs.1, hs.2]
  have hs₄ : ENNReal.ofReal (4*s^2)≤4 := by
    exact (ENNReal.ofReal_le_ofReal (show 4*s^2≤4 by linarith)).trans_eq (by norm_num)
  have hI : (∫⁻x, scoreEnergy C t Λ ζ s x p ∂Λ.fst)≤
      2*gaussianInitialScore C t Λ+ENNReal.ofReal (4*s^2)*initCap C*k :=
    VisitTerminalGaussianPointwise.initial_score C ht u Λ ν hKL ζ hs hp hmax
  have hD : (∫⁻x, deltaEnergy C t Λ ζ s x p ∂Λ.fst)≤
      2*gaussianInitialDelta C t Λ+ENNReal.ofReal (4*s^2)*deltaCap C*k :=
    VisitTerminalGaussianPointwise.initial_delta C ht u Λ ν hKL ζ hs hp hmax
  have hi : actualInitial C t Λ ζ s p≤
      2*(gaussianInitialScore C t Λ+gaussianInitialDelta C t Λ)+4*(initCap C+deltaCap C)*k := by
    unfold actualInitial
    calc
      _ ≤ (2*gaussianInitialScore C t Λ+4*initCap C*k)+
          (2*gaussianInitialDelta C t Λ+4*deltaCap C*k) :=
        add_le_add (hI.trans (by gcongr)) (hD.trans (by gcongr))
      _ = _ := by ring
  let m := localCap C .lag+localCap C .vel+localCap C .residual
  let g := fun c : Choice C => gaussianLocal C u Λ c ζ s p .lag+
     gaussianLocal C u Λ c ζ s p .vel+gaussianLocal C u Λ c ζ s p .residual
  have hl (c : Choice C) : actualLocal C u Λ c ζ s p .lag+actualLocal C u Λ c ζ s p .vel+
      actualLocal C u Λ c ζ s p .residual≤2*g c+4*m*k := by
    apply (add_le_add (add_le_add (hlocal c .lag) (hlocal c .vel)) (hlocal c .residual)).trans_eq
    dsimp only [g,m]; ring
  unfold phaseEnergy gaussianAll phaseCap
  refine (add_le_add hi (Finset.sum_le_sum fun i _ =>hl (a i))).trans_eq ?_
  rw [Finset.sum_add_distrib, ←Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp only [m,g,k]
  ring

end
end ColdStartV13.VisitTerminalNativeTail
#print axioms ColdStartV13.VisitTerminalNativeTail.native

