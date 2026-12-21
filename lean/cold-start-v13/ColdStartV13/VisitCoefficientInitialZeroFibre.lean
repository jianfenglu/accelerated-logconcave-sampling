import ColdStartV13.VisitCoefficientZeroLaw
import ColdStartV13.VisitCoefficientZeroAdjoint
import ColdStartV13.VisitCoefficientLocalEndpoint
import ColdStartV13.VisitCoefficientInitialOmega
import ColdStartV13.VisitCoefficientFreshRefresh
import ColdStartV13.VisitCoefficientInitialEndpoint
import ColdStartV13.VisitTerminalMaterialENN
import ColdStartV13.VisitCoefficientZeroMatrix
import ColdStartV13.VisitCoefficientTableSelection
import ColdStartV13.VisitCoefficientPrecisionCeiling
import ColdStartV13.VisitCoefficientScaledPricing
namespace ColdStartV13.VisitCoefficientInitialZeroFibre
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

open ColdStartV13.VisitCoefficientFreshRefresh ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientInitialBareRows

open ColdStartV13.VisitCoefficientZeroLaw ColdStartV13.VisitCoefficientZeroAdjoint
open ColdStartV13.VisitCoefficientLocalBareDirection

open ColdStartV13.VisitCoefficientInitialBareMotion ColdStartV13.VisitCoefficientInitialNativePrice
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitCoefficientInitialOmega
open ColdStartV13.VisitInitialLagMarkedEnergy

def gaussianScore (C : Data d) (t : ℝ) (x z : X) (k : Bool×Fin d) :=
  let T := includeBlock false x+includeBlock true z
  let F := VisitCoefficientConcreteInitial.matrix C t
  let P := initialP C.p C.H d
  mark C.frame t x z (which k.1) k.2-gauss F P k T (includeBlock true z)

theorem actual_score (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (μ : Measure X) [IsProbabilityMeasure μ] (x : X)
    (ζ : Reduction C.p C.H) {p : ℝ} (hp : 10≤p) (y : ArraySpace (Total C.p C.H+1) d) (k : Bool×Fin d) :
    let β := gain p
    let e := full β (VisitCoefficientPhysicalPath.retained C.p C.H ζ 0)
    residual μ β e (bareScore C t x k) (scoreN C t x k) y=gaussianScore C t x (zslot C y) k := by
  intro β e
  let T := initialT C.p C.H d x
  let P := initialP C.p C.H d
  let F := VisitCoefficientConcreteInitial.matrix C t
  have hzero : P.comp (lift e)=0 := by
    ext1 v
    change (initialP C.p C.H d) (lift e v)=0
    simpa only [e,zero_smul] using (initial_actual ζ β 0 v).1
  have hd : fderiv ℝ T y=P := (P.hasFDerivAt.const_add _).fderiv
  have hf := (VisitCoefficientConcreteInitial.native C ht).1
  exact compressed μ (physical_gain hp).2.2 e (bareScore C t x k) T P F k y
    (P.differentiableAt.const_add _) (hf.of_le (by simp)) (by rw [hd]) hzero

theorem actual_delta (C : Data d) (t : ℝ) (μ : Measure X) (x : X) (ζ : Reduction C.p C.H) {p : ℝ}
    (y : ArraySpace (Total C.p C.H+1) d) (k : Fin d) :
    let β := gain p
    let e := full β (VisitCoefficientPhysicalPath.retained C.p C.H ζ 0)
    residual μ β e (bareDelta C t x k) (fun _=>0) y=mark C.frame t x (zslot C y) .delta k := by
  simp [VisitCoefficientMaterialAdjoint.residual,rowAdjoint,ClockWeightedDivergence.divergence,bareDelta,elem]

theorem marginal (C : Data d) (μ : Measure X) [IsProbabilityMeasure μ] (ζ : Reduction C.p C.H)
    {p : ℝ} (hp : 10≤p) (g : X→ℝ≥0∞) (hg : Measurable g) :
    let β := gain p
    let e := full β (VisitCoefficientPhysicalPath.retained C.p C.H ζ 0)
    let L := (sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y,g (zslot C y) ∂L) = ∫⁻ z,g z ∂stdGaussian X := by
  intro β e L
  let H := fun y=>g (zslot C y)
  have hH : Measurable H := hg.comp (zslot C).measurable
  have hh := initial_zero C μ ζ hp H hH
  rw [show (∫⁻ y,g (zslot C y) ∂L) = _ from hh]
  simp only [H,zslot,refresh_read,lintegral_const,measure_univ,mul_one]

theorem score_eq (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (x : X) {p : ℝ} (hp : 10≤p) :
    scoreEnergy C t Λ ζ 0 x p=∫⁻ z,ENNReal.ofReal (∑k,(gaussianScore C t x z k)^2) ∂stdGaussian X := by
  let μ := Λ.condKernel x
  let β := gain p
  let e := full β (VisitCoefficientPhysicalPath.retained C.p C.H ζ 0)
  let B := bareScore C t x
  let N := scoreN C t x
  let T := initialT C.p C.H d x
  let P := initialP C.p C.H d
  let G := fun z=>ENNReal.ofReal (∑k,(gaussianScore C t x z k)^2)
  have hT : ContDiff ℝ 2 T := contDiff_const.add P.contDiff
  have hN (k) : ContDiff ℝ 2 (N k) := (rowMap P k).contDiff.comp (((VisitCoefficientConcreteInitial.native C ht).1.of_le (by simp)).comp hT)
  have hReg (k) := VisitCoefficientResidualMotion.smooth μ (physical_gain hp).2.2 e (B k) (elem_reg C ht x _ _ 1) (N k) (hN k)
  let port₀ := port (d:=d) ((0 : Fin (Total C.p C.H)).castSucc)
  have hproj (z : X) : zslot C (port₀ z)=z := by ext j;change port _ z (_,j)=z j;simp [port_at]
  have hg (k) : Measurable (fun z=>gaussianScore C t x z k) := by
    have hh := (hReg k).continuous.measurable.comp port₀.measurable
    convert! hh using 1
    funext z
    exact ((actual_score C ht μ x ζ hp (port₀ z) k).trans (congrArg (fun a=>gaussianScore C t x a k) (hproj z))).symm
  have hG : Measurable G := (Finset.measurable_sum _ (fun k _=>(hg k).pow_const 2)).ennreal_ofReal
  change (∫⁻ y,ENNReal.ofReal (∑ k,(residual μ β e (B k) (N k) y)^2) ∂_) = _
  simp_rw [show ∀ y k,residual μ β e (B k) (N k) y=gaussianScore C t x (zslot C y) k from fun y k=>actual_score C ht μ x ζ hp y k]
  exact marginal C μ ζ hp G hG

theorem delta_eq (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (x : X) {p : ℝ} (hp : 10≤p) :
    deltaEnergy C t Λ ζ 0 x p=∫⁻ z,ENNReal.ofReal (‖mark C.frame t x z .delta‖^2) ∂stdGaussian X := by
  let μ := Λ.condKernel x
  let β := gain p
  let e := full β (VisitCoefficientPhysicalPath.retained C.p C.H ζ 0)
  let G := fun z=>ENNReal.ofReal (‖mark C.frame t x z .delta‖^2)
  have hG : Measurable G := (((reg C ht x .delta 1).continuous.norm.pow 2).measurable).ennreal_ofReal
  change (∫⁻ y,ENNReal.ofReal (∑ k,(residual μ β e (bareDelta C t x k) (fun _=>0) y)^2) ∂_) = _
  simp_rw [show ∀ y k,residual μ β e (bareDelta C t x k) (fun _=>0) y=mark C.frame t x (zslot C y) .delta k from fun y k=>actual_delta C t μ x ζ y k]
  simp_rw [←EuclideanSpace.real_norm_sq_eq]
  exact marginal C μ ζ hp G hG
end
end ColdStartV13.VisitCoefficientInitialZeroFibre
#print axioms ColdStartV13.VisitCoefficientInitialZeroFibre.score_eq
#print axioms ColdStartV13.VisitCoefficientInitialZeroFibre.delta_eq
