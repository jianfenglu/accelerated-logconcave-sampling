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
namespace ColdStartV13.VisitCoefficientLocalZeroFibre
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

def slots (w g : X) : W := includeBlock (some false) w+includeBlock (some true) g
def Y0 (r : ℝ) (x w g : X) : W := includeBlock none (r⁻¹ • x)+slots w g
def gaussianE (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H) (term : Bool) (f : Field)
    (x w g : X) (k : Option Bool×Fin d) :=
  let r := radius C.q i.val (List.ofFn a.2)
  let T := Y0 r x w g
  let P := localP (d:=d) (nodeSlot C i a)
  let F := mtx C u i a term f
  bareField C u i a term f x (marksCLM d T) k-gauss F P k T (slots w g)

theorem refreshed (C : Data d) (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (u : C.ClockChoice)
    (i : Root C.p) (a : Prefix C.p C.H) (term : Bool) (f : Field) (ζ : Reduction C.p C.H) {s p : ℝ} (hp : 10≤p)
    (k : Option Bool×Fin d) (w g : X) (y : ArraySpace (Total C.p C.H+1) d) :
    let j := nodeSlot C i a
    let β := gain p
    let e := full β (localRetained ζ j s 0)
    let B := nativeBare C u i a term f x k
    let N := localN C u x i a term f k
    residual μ β e B N (double j w g y)=gaussianE C u i a term f (center C.frame x i.val (List.ofFn a.2) y) w g k := by
  intro j β e B N
  let l := List.ofFn a.2
  let r := radius C.q i.val l
  let T := localT C x i a
  let P := localP (d:=d) j
  let z := double j w g y
  let ac := center C.frame x i.val l y
  have hz : P.comp (lift e)=0 := by
    ext1 v
    change (localP (d:=d) j) (lift (full β (localRetained ζ j s 0)) v)=0
    simpa only [zero_mul,zero_smul] using (local_actual ζ j β s 0 v).1
  obtain ⟨hT,_,_,hclosed,_,_,_⟩ := VisitCoefficientNativeChartData.native C x r i.val l j (slot_at C i a) ζ β s 0
  have hcl : (fderiv ℝ T z).comp P.adjoint=P.comp P.adjoint := ContinuousLinearMap.ext (hclosed z)
  have h := compressed μ (physical_gain hp).2.2 e B T P (mtx C u i a term f) k z
    (hT.differentiable (by simp) z) (regular C u i a term f) hcl hz
  obtain ⟨hc,hw,hg⟩ := values C x i a w g y
  change center C.frame x i.val l z=ac at hc
  change readBlock (noise j).castSucc z=w at hw
  change readBlock (active j).castSucc z=g at hg
  have hP : P z=slots w g := by simp only [P,localP,add_apply,ContinuousLinearMap.comp_apply,hw,hg,slots]
  have hTy : T z=Y0 r ac w g := by change includeBlock none (r⁻¹ • center C.frame x i.val l z)+P z=_;rw [hc,hP];rfl
  change residual μ β e B N z=_
  apply h.trans
  change bareField C u i a term f (center C.frame x i.val l z) (marksCLM d (T z)) k-gauss _ P k (T z) (P z)=_
  rw [hc,hTy,hP]
  rfl

theorem energy_eq (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (x : X) (i : Root C.p) (a : Prefix C.p C.H)
    (term : Bool) (f : Field) (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p) :
    let μ := Λ.condKernel x
    let β := gain p
    let j := nodeSlot C i a
    let e := full β (localRetained ζ j s 0)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let c := center C.frame x i.val (List.ofFn a.2)
    VisitCoefficientLocalEndpoint.energy C u i a term f Λ ζ 0 s x p =
      ∫⁻ y,∫⁻ w,∫⁻ g,ENNReal.ofReal (∑k,(gaussianE C u i a term f (c y) w g k)^2) ∂stdGaussian X ∂stdGaussian X ∂law := by
  intro μ β j e law c
  let B := nativeBare C u i a term f x
  let N := localN C u x i a term f
  let G := fun y=>ENNReal.ofReal (∑k,(residual μ β e (B k) (N k) y)^2)
  let l := List.ofFn a.2
  let r := radius C.q i.val l
  have hT := (VisitCoefficientNativeChartData.native C x r i.val l j (slot_at C i a) ζ β s 0).1
  have hB := (priced C ht u μ x i a ζ ⟨0,by simp⟩ hs hp term f).1
  have hN (k) : ContDiff ℝ 2 (N k) := (rowMap (localP (d:=d) j) k).contDiff.comp ((regular C u i a term f).comp (hT.of_le (by simp)))
  have hg : Measurable G := (Finset.measurable_sum _ (fun k _=>
     ((VisitCoefficientResidualMotion.smooth μ (physical_gain hp).2.2 e (B k) (hB k) (N k) (hN k)).continuous.pow 2).measurable)).ennreal_ofReal
  apply (local_zero C μ i a ζ ⟨hs.1.le,hs.2⟩ hp G hg).trans
  apply lintegral_congr;intro y;apply lintegral_congr;intro w;apply lintegral_congr;intro g
  simp only [G,B,N,e,β,j,c,refreshed C μ x u i a term f ζ hp]
end
end ColdStartV13.VisitCoefficientLocalZeroFibre
#print axioms ColdStartV13.VisitCoefficientLocalZeroFibre.energy_eq
