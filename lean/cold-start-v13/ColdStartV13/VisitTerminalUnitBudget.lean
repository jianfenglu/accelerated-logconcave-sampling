import ColdStartV13.VisitTerminalScheduledBorel
import ColdStartV13.VisitTerminalPhysicalPath
import ColdStartV13.VisitTerminalBorelSource
namespace ColdStartV13.VisitTerminalUnitBudget
open ColdStartV13.VisitTerminalScheduledBorel
open ColdStartV13.VisitTerminalSourceTable ColdStartV13.VisitTerminalBorelSource
open ColdStartV13.GibbsCurvature ColdStartV13.VisitPositionHessianRoot ColdStartV13.VisitCoefficientJointFramePrice
open ColdStartV13.V13PosteriorForce ColdStartV13.ForceMixing
open scoped Topology
open ColdStartV13.VisitTerminalSelectedTable
open ColdStartV13.VisitTerminalScheduled
open ColdStartV13.VisitCoefficientScheduledBank ColdStartV13.VisitTerminalNativeHessian
open ColdStartV13.KineticPhaseEntropyBudget ColdStartV13.TauCetiPort InformationTheory
open Finset Real Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitActualPathPriceExternal ColdStartV13.ClockPathSpareRieszBank
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitMomentumRegression ColdStartV13.OuterTableColumns
open scoped ENNReal
open ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitPrecisionAverage
open ColdStartV13.ClockScheduledHstarPrice
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem true_sum (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (hKL : klDiv μ (stdGaussian X)≠⊤) (x : X)
    (ζ : Reduction C.p C.H) (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16))
    {p₀ : ℝ} (hp : 10≤p₀) (hmax : p₀≤endPoint C.L+6) :
    (∫⁻ p in Icc p₀ (p₀+1),∑j : C.Idx,rowCost C t u μ x ζ s p j) ≤ klDiv μ (stdGaussian X) := by
  let ν := volume.restrict (Icc p₀ (p₀+1))
  have hM (j : C.Idx) : AEMeasurable (fun p=>rowCost C t u μ x ζ s p j) ν := by
    have hm := scheduled C ht u (Kernel.const ℝ μ) x (fun _=>ζ) (fun _=>s) (fun p=>max 10 p)
      (fun _=>hs) (fun p=>le_max_left 10 p) (measurable_const.max measurable_id) (fun _=>measurable_const) j
    apply hm.aemeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ:=volume) (s:=Icc p₀ (p₀+1))] with p hp'
    simp only [max_eq_right (hp.trans hp'.1),Kernel.const_apply]
  rw [lintegral_finsetSum' _ (fun j _=>hM j)]
  exact source_window C ht u μ hKL x ζ s hs hp hmax

end
end ColdStartV13.VisitTerminalUnitBudget
#print axioms ColdStartV13.VisitTerminalUnitBudget.true_sum
