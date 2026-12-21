import ColdStartV13.VisitCoefficientLocalEndpoint
import ColdStartV13.VisitCoefficientInitialOmega
import ColdStartV13.VisitCoefficientFreshRefresh
import ColdStartV13.VisitCoefficientInitialEndpoint
import ColdStartV13.VisitTerminalMaterialENN
import ColdStartV13.VisitCoefficientZeroMatrix
import ColdStartV13.VisitCoefficientTableSelection
import ColdStartV13.VisitCoefficientPrecisionCeiling
import ColdStartV13.VisitCoefficientScaledPricing
namespace ColdStartV13.VisitCoefficientZeroLaw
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

theorem refresh_meas {m : ℕ} (j : Fin m) : Measurable (fun v : ArraySpace m d×X=>refresh j v.2 v.1) := by
  unfold refresh VisitRankOneGaussian.replaceProjection
  fun_prop

theorem two {m : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : 0<β) (hb' : β^2<1)
    (e : Fin m→ℝ) (he : (∑ k,e k^2)=β^2) (i j : Fin m) (hi : e i=0) (hj : e j=0)
    (G : ArraySpace m d→ℝ≥0∞) (hG : Measurable G) :
    let L := (sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y,G y ∂L) = ∫⁻ y,∫⁻ w,∫⁻ g,G (refresh j g (refresh i w y)) ∂stdGaussian X ∂stdGaussian X ∂L := by
  intro L
  let f := fun y=>∫⁻ g,G (refresh j g y) ∂stdGaussian X
  have hf : Measurable f := (hG.comp (refresh_meas j)).lintegral_prod_right'
  exact (expectation μ hb hb' e he j hj G hG).trans (expectation μ hb hb' e he i hi f hf)

def double {p H : ℕ} (j : Fin (size p H)) (w g : X) (y : ArraySpace (Total p H+1) d) :=
  refresh (active j).castSucc g (refresh (noise j).castSucc w y)

theorem values (C : Data d) (x : X) (i : Root C.p) (a : Prefix C.p C.H) (w g : X) (y : ArraySpace (Total C.p C.H+1) d) :
    let j := nodeSlot C i a
    let l := List.ofFn a.2
    let z := double j w g y
    center C.frame x i.val l z=center C.frame x i.val l y ∧ readBlock (noise j).castSucc z=w ∧ readBlock (active j).castSucc z=g := by
  intro j l z
  have h₁ : (active j).castSucc≠(noise j).castSucc := fun h=>(noise_ne_active j) (Fin.castSucc_injective _ h.symm)
  refine ⟨?_,?_,refresh_read _ _ _⟩
  · apply actual_center C.frame x _ _ j i.val l (slot_at C i a)
    intro k hk hn
    simp only [keep_block,z,double,refresh_other _ _ (fun h=>hk (Fin.castSucc_injective _ h)),
      refresh_other _ _ (fun h=>hn (Fin.castSucc_injective _ h))]
  · exact (refresh_other _ _ h₁.symm _ _).trans (refresh_read _ _ _)

theorem local_zero (C : Data d) (μ : Measure X) [IsProbabilityMeasure μ] (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (G : ArraySpace (Total C.p C.H+1) d→ℝ≥0∞) (hG : Measurable G) :
    let β := gain p
    let j := nodeSlot C i a
    let e := full β (localRetained ζ j s 0)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y,G y ∂law) = ∫⁻ y,∫⁻ w,∫⁻ g,G (double j w g y) ∂stdGaussian X ∂stdGaussian X ∂law := by
  intro β j e law
  obtain ⟨hb,_,hb'⟩ := physical_gain hp
  have hm := (VisitCoefficientPhysicalPath.local_path (p:=C.p) C.p1 ζ j hs (show (0:ℝ)∈Set.Icc (0:ℝ) 1 by simp) (VisitTerminalPhysicalPath.bound hp)).1
  have hg : e (active j).castSucc=0 := by simp only [e,full,Fin.lastCases_castSucc,localRetained,ite_true,zero_mul]
  exact two μ hb hb' e hm (noise j).castSucc (active j).castSucc (zero_W ζ j s 0 β) hg G hG

theorem initial_zero (C : Data d) (μ : Measure X) [IsProbabilityMeasure μ] (ζ : Reduction C.p C.H)
    {p : ℝ} (hp : 10≤p) (G : ArraySpace (Total C.p C.H+1) d→ℝ≥0∞) (hG : Measurable G) :
    let β := gain p
    let e := full β (retained C.p C.H ζ 0)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y,G y ∂law)=∫⁻ y,∫⁻ z,G (refresh ((0:Fin (Total C.p C.H)).castSucc) z y) ∂stdGaussian X ∂law := by
  intro β e law
  obtain ⟨hb,_,hb'⟩ := physical_gain hp
  have hm := (VisitCoefficientPhysicalPath.initial_path C.p1 ζ (show (0:ℝ)∈Set.Icc (0:ℝ) (1/16) by constructor <;> norm_num)
    (VisitTerminalPhysicalPath.bound hp)).1
  have hz : e ((0:Fin (Total C.p C.H)).castSucc)=0 := by simp only [e,full,Fin.lastCases_castSucc,VisitCoefficientPhysicalPath.retained,zero_mul]
  exact expectation μ hb hb' e hm _ hz G hG
end
end ColdStartV13.VisitCoefficientZeroLaw
#print axioms ColdStartV13.VisitCoefficientZeroLaw.local_zero
#print axioms ColdStartV13.VisitCoefficientZeroLaw.initial_zero
