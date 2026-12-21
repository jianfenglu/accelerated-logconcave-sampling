import ColdStartV13.VisitTerminalScheduledBorel
import ColdStartV13.VisitTerminalCharts
import ColdStartV13.VisitTerminalPhysicalPath
import ColdStartV13.VisitTerminalBorelSource
namespace ColdStartV13.VisitTerminalNativeFubini
open ColdStartV13.VisitTerminalScheduledBorel ColdStartV13.VisitTerminalCharts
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

variable {T : Type*} [MeasurableSpace T]
theorem rendered_local (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsFiniteMeasure Λ] (x : T→X) (hx : Measurable x) (ζ : Reduction C.p C.H)
    (i : Fin (size C.p C.H)) (s θ p : T→ℝ) (hs : Measurable s) (hθ : Measurable θ) (hp : Measurable p)
    (j : C.Idx) :
    Measurable (fun r=>rowCost C t u (Λ.condKernel (x r)) (x r) (localChart ζ i (θ r))
      (clip (1/16) (s r)) (max 10 (p r)) j) := by
  let s' := fun r=>clip (1/16) (s r)
  have hS : Measurable s' := (clip_meas _).comp hs
  have hret (k : Fin (Total C.p C.H)) :
      Measurable (fun r=>retained C.p C.H (localChart ζ i (θ r)) (s' r) k) := by
    have h₁ := (local_chart_meas ζ i 1 k).comp hθ
    simpa only [retained,one_mul,Function.comp_def,Pi.mul_def] using hS.mul h₁
  exact scheduled_joint C ht u (Λ.condKernel.comap x hx) x hx (fun r=>localChart ζ i (θ r)) s'
    (fun r=>max 10 (p r)) (fun r=>clip_mem (by norm_num) (s r)) (fun _=>le_max_left ..)
    (measurable_const.max hp) hret j

theorem rendered_initial (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsFiniteMeasure Λ] (x : T→X) (hx : Measurable x) (ζ : Reduction C.p C.H)
    (s p : T→ℝ) (hs : Measurable s) (hp : Measurable p) (j : C.Idx) :
    Measurable (fun r=>rowCost C t u (Λ.condKernel (x r)) (x r) ζ (clip (1/16) (s r)) (max 10 (p r)) j) := by
  exact scheduled_joint C ht u (Λ.condKernel.comap x hx) x hx (fun _=>ζ) (fun r=>clip (1/16) (s r))
    (fun r=>max 10 (p r)) (fun r=>clip_mem (by norm_num) (s r)) (fun _=>le_max_left ..)
    (measurable_const.max hp) (fun _=>((clip_meas _).comp hs).mul_const _) j

end
end ColdStartV13.VisitTerminalNativeFubini
#print axioms ColdStartV13.VisitTerminalNativeFubini.rendered_local
#print axioms ColdStartV13.VisitTerminalNativeFubini.rendered_initial
