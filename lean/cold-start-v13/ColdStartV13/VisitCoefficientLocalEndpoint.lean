import ColdStartV13.VisitCoefficientLocalNativePrice
import ColdStartV13.VisitCoefficientInitialEndpoint
import ColdStartV13.VisitTerminalMaterialENN
import ColdStartV13.VisitCoefficientZeroMatrix
import ColdStartV13.VisitCoefficientTableSelection
import ColdStartV13.VisitCoefficientPrecisionCeiling
import ColdStartV13.VisitCoefficientScaledPricing
namespace ColdStartV13.VisitCoefficientLocalEndpoint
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

def localT (C : Data d) (x : X) (i : Root C.p) (a : Prefix C.p C.H) :=
  let l := List.ofFn a.2
  chart C.frame (radius C.q i.val l) x i.val l (nodeSlot C i a)
def localN (C : Data d) (u : C.ClockChoice) (x : X) (i : Root C.p) (a : Prefix C.p C.H) (term : Bool) (f : Field) :=
  Nrow (localT C x i a) (localP (d:=d) (nodeSlot C i a)) (mtx C u i a term f)

def energy (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H) (term : Bool) (f : Field)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (θ s : ℝ) (x : X) (p : ℝ) :=
  let β := gain p
  energyAt (Λ.condKernel x) β (full β (localRetained ζ (nodeSlot C i a) s θ))
    (nativeBare C u i a term f x) (localN C u x i a term f)

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (x : X) (hKL : klDiv (Λ.condKernel x) (stdGaussian X)≠⊤)
    (i : Root C.p) (a : Prefix C.p C.H) (term : Bool) (f : Field)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p) :
    let E := energy C u i a term f Λ ζ
    let j := nodeSlot C i a
    E 1 s x p≤2*E 0 s x p+4*(∫⁻ θ in Ioc (0:ℝ) 1,
      mulC C s p f*billRows C t u (Λ.condKernel x) x (localChart ζ j θ) (clip (1/16) s) p) := by
  intro E j
  let μ := Λ.condKernel x
  let β := gain p
  let e := fun θ=>full β (localRetained ζ j s θ)
  let h := fun θ=>tangent β (localRetained ζ j s θ) (localDirection ζ j s)
  let l := List.ofFn a.2
  let r := radius C.q i.val l
  let B := nativeBare C u i a term f x
  let N := localN C u x i a term f
  let law := fun θ=>(sourceRetainedJoint μ (axis β (e θ)) β).fst
  let g := fun θ=>billRows C t u μ x (localChart ζ j θ) (clip (1/16) s) p
  have hB : ∀k,ContDiff ℝ 1 (B k) := (priced C ht u μ x i a ζ ⟨0,by simp⟩ hs hp term f).1
  have hT := (VisitCoefficientNativeChartData.native C x r i.val l j (slot_at C i a) ζ β s 0).1
  have hN (k) : ContDiff ℝ 2 (N k) := (rowMap (localP (d:=d) j) k).contDiff.comp ((regular C u i a term f).comp (hT.of_le (by simp)))
  obtain ⟨J,hJ,ho,hd,hc,hlen,_,_⟩ := VisitTerminalPhysicalPath.local_path C.p1 ζ j ⟨hs.1.le,hs.2⟩ hp
  obtain ⟨hb,_,hb'⟩ := physical_gain hp
  have hg : Measurable g := by
    have hh := local_meas C ht u Λ (fun _ : ℝ=>x) measurable_const ζ j (fun _=>s) id (fun _=>p) measurable_const measurable_id measurable_const
    simpa only [id_eq,max_eq_right hp] using hh
  let U := fun θ k y=>material μ β (e θ) (h θ) B (localT C x i a) (localP j) (mtx C u i a term f) k y
  have hu : ∀ᵐ θ ∂volume.restrict (Ioc (0:ℝ) 1),Priced (law θ) (fun y=>∑k,(U θ k y)^2) (mulC C s p f*g θ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    let Θ : Icc (0:ℝ) 1 := ⟨θ,hθ.1.le,hθ.2⟩
    have he : localChart ζ j θ=atReduction ζ j Θ := by unfold localChart;congr 1;apply Subtype.ext;exact clip_eq Θ.property
    have hh := (priced C ht u μ x i a ζ Θ hs hp term f).2
    simpa only [g,he,law,U,B,e,h,localT,j,β,Θ,clip_eq (show s∈Icc (0:ℝ) (1/16) from ⟨hs.1.le,hs.2⟩)] using hh
  have HH := VisitTerminalMaterialENN.priced μ hb hb' hKL (by norm_num : (0:ℝ)≤1) e h hJ ho hd hc hlen B hB N hN
    (fun θ=>mulC C s p f*g θ) (measurable_const.mul hg).aemeasurable hu
  simpa [sub_zero,mul_one,E,energy,energyAt,β,e,h,μ,B,N,g,j] using HH
end
end ColdStartV13.VisitCoefficientLocalEndpoint
#print axioms ColdStartV13.VisitCoefficientLocalEndpoint.actual
