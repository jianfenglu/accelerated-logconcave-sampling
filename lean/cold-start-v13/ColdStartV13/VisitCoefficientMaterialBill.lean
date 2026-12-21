import ColdStartV13.VisitCoefficientActiveBudget
import ColdStartV13.VisitCoefficientScaledPricing
namespace ColdStartV13.VisitCoefficientMaterialBill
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
variable {d : ℕ}
local notation "X" => Space d
local notation "N" => Fin (Module.finrank ℝ X)

theorem score (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (θ : Icc (0:ℝ) 1)
    {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p) (terminal : Bool) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let T := chart C.frame r x i.val l j
    let β := gain p
    let e := full β (localRetained ζ j s θ)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let h := tangent β (localRetained ζ j s θ) (localDirection ζ j s)
    let P := localP (d:=d) j
    let F := fittedCorrection terminal C.frame hr.1 hr.2 0 (u i a)
    let N₀ := physicalN none r F
    let ζ' := atReduction ζ j θ
    ∀ (B : Option Bool×Fin d→ArraySpace (Total C.p C.H+1) d→ℝ), (∀ k,ContDiff ℝ 1 (B k)) →
      let bare := ∫⁻ y,ENNReal.ofReal (∑ k,(VisitCoefficientScheduledMaterial.motion μ β e h B k y)^2) ∂law
      let rows := ∑ k,rowCost C t u μ x ζ' s p (grid C i a k)
      Priced law (fun y=>∑ k,(material μ β e h B T P N₀ k y)^2)
        (3*(bare+ENNReal.ofReal (VisitCoefficientScaledPricing.scale (12*priceC C.q) C.a p (2*s))*rows)) := by
  intro l r hr j T β e law h P F N₀ ζ' B hB bare rows
  obtain ⟨hb,hβ,hβ1⟩ := physical_gain hp
  obtain ⟨hHm,_,hH0,_,hHR,_⟩ := local_step C ht u μ x i a ζ θ ⟨hs.1.le,hs.2⟩ hp
  let Vb := fun (y : ArraySpace (Total C.p C.H+1) d) k=>column μ β (normalizedRead β e y) k
  let H := fun y=>∑ k : Option N,cube C hr.1 hr.2 (T y) (Vb y k)
  apply VisitCoefficientScaledPricing.unperturbed law _ (fun y=>∑ k,(VisitCoefficientScheduledMaterial.motion μ β e h B k y)^2)
    H C.a p (2*s) (12*priceC C.q) C.pars.1 (by linarith) (motion_meas μ hβ1 e h B hB) hHm
    (fun _=>sum_nonneg (fun _ _=>sq_nonneg _)) hH0 rows (le_of_eq hHR)
  exact score_priced C x i.val l j (slot_at C i a) ζ hr.1 hr.2 terminal (u i a).property hs θ.property
    μ hb (by linarith) hβ B hB

theorem skew (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (θ : Icc (0:ℝ) 1)
    {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p) (terminal : Bool) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let T := chart C.frame r x i.val l j
    let β := gain p
    let e := full β (localRetained ζ j s θ)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let h := tangent β (localRetained ζ j s θ) (localDirection ζ j s)
    let P := localP (d:=d) j
    let F := fittedCorrection terminal C.frame hr.1 hr.2 0 (u i a)
    let S := flow C hr.1 hr.2
    let A := fun v=>S v (endpoint (C.q^2))
    let N₀ := corrected (1/2) F (nativeSkew A r)
    let ζ' := atReduction ζ j θ
    ∀ (B : Option Bool×Fin d→ArraySpace (Total C.p C.H+1) d→ℝ), (∀ k,ContDiff ℝ 1 (B k)) →
      let bare := ∫⁻ y,ENNReal.ofReal (∑ k,(VisitCoefficientScheduledMaterial.motion μ β e h B k y)^2) ∂law
      let rows := ∑ k,rowCost C t u μ x ζ' s p (grid C i a k)
      Priced law (fun y=>∑ k,(material μ β e h B T P N₀ k y)^2)
        (3*(bare+ENNReal.ofReal (VisitCoefficientScaledPricing.scale (VisitSkewMarkPolynomial.P C.q) C.a p (2*s))*(rows+4*rowCost C t u μ x ζ' s p (prefixAddr C i a)))) := by
  intro l r hr j T β e law h P F S A N₀ ζ' B hB bare rows
  obtain ⟨hb,hβ,hβ1⟩ := physical_gain hp
  obtain ⟨hHm,hJm,hH0,hJ0,hHR,hJR⟩ := local_step C ht u μ x i a ζ θ ⟨hs.1.le,hs.2⟩ hp
  let Vb := fun (y : ArraySpace (Total C.p C.H+1) d) k=>column μ β (normalizedRead β e y) k
  let H := fun y=>∑ k : Option N,cube C hr.1 hr.2 (T y) (Vb y k)
  let J := fun y=>∑ k : Option N,axisRef C r S (T y) (Vb y k)
  apply VisitCoefficientScaledPricing.source law _ (fun y=>∑ k,(VisitCoefficientScheduledMaterial.motion μ β e h B k y)^2)
    H J C.a p (2*s) (VisitSkewMarkPolynomial.P C.q) C.pars.1 (by linarith)
    (motion_meas μ hβ1 e h B hB) hHm hJm (fun _=>sum_nonneg (fun _ _=>sq_nonneg _)) hH0 hJ0
    rows _ (le_of_eq hHR) hJR
  exact VisitCoefficientCanonicalSkew.priced C x i.val l j (slot_at C i a) ζ hr.1 hr.2 terminal (u i a).property hs θ.property
    μ hb (by linarith) hβ B hB

theorem initial (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let T := initialT C.p C.H d x
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let h := tangent β (retained C.p C.H ζ s) (bare C.p C.H ζ)
    let P := initialP C.p C.H d
    ∀ (B : Bool×Fin d→ArraySpace (Total C.p C.H+1) d→ℝ), (∀ k,ContDiff ℝ 1 (B k)) →
      let bare := ∫⁻ y,ENNReal.ofReal (∑ k,(VisitCoefficientScheduledMaterial.motion μ β e h B k y)^2) ∂law
      let rows := ∑ k,rowCost C t u μ x ζ s p (root C k)
      Priced law (fun y=>∑ k,(material μ β e h B T P (VisitCoefficientConcreteInitial.matrix C t) k y)^2)
        (3*(bare+ENNReal.ofReal (VisitCoefficientScaledPricing.scale (12*priceC C.q) C.a p 2)*rows)) := by
  intro T β e law h P B hB bare rows
  obtain ⟨hb,hβ,hβ1⟩ := physical_gain hp
  obtain ⟨hH,hH0,hR⟩ := VisitCoefficientActiveBudget.initial C ht u μ x ζ hs hp
  let Vb := fun (y : ArraySpace (Total C.p C.H+1) d) k=>column μ β (normalizedRead β e y) k
  let H := fun y=>∑ k : Option N,energy C (T y) (Vb y k)
  apply VisitCoefficientScaledPricing.unperturbed law _ (fun y=>∑ k,(VisitCoefficientScheduledMaterial.motion μ β e h B k y)^2)
    H C.a p 2 (12*priceC C.q) C.pars.1 (by linarith) (motion_meas μ hβ1 e h B hB) hH
    (fun _=>sum_nonneg (fun _ _=>sq_nonneg _)) hH0 rows (le_of_eq hR)
  exact VisitCoefficientConcreteInitial.priced C x ζ ht hs μ hb (by linarith) hβ B hB
end
end ColdStartV13.VisitCoefficientMaterialBill
#print axioms ColdStartV13.VisitCoefficientMaterialBill.score
#print axioms ColdStartV13.VisitCoefficientMaterialBill.skew
#print axioms ColdStartV13.VisitCoefficientMaterialBill.initial
