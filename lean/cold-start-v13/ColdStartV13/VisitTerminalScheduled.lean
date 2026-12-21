import ColdStartV13.VisitCoefficientScheduledBank
import ColdStartV13.VisitTerminalNativeHessian
namespace ColdStartV13.VisitTerminalScheduled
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
noncomputable section
variable {p H d : ℕ}
local notation "X" => Space d

theorem per_phase_row (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p C.H) (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (j : C.Idx) {a₀ : ℝ} (hbase : 10≤a₀) :
    let v := direction C.p C.H ζ
    let b := amplitude (normFactor C.p C.H ζ) s
    let w := (C.w t u j).d
    let P := fun x=>Λ.condKernel x
    (∫⁻ x,(∫⁻ p : ℝ in Set.Icc a₀ (a₀+1),
       ∫⁻ y,rowPrice (P x) v b p C.U C.a w x (C.obs t u j x) y
         ∂(sourceRetainedJoint (P x) (axis (gain p) (full (gain p) (retained C.p C.H ζ s))) (gain p)).fst) ∂Λ.fst) ≤
        ENNReal.ofReal (5*C.a*(a₀+2)+40*C.a*(a₀+2)^3)*
        ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  intro v b w P
  let K := fun x=>klDiv (Λ.condKernel x) (stdGaussian X)
  let E := klDiv Λ (Λ.fst.prod (stdGaussian X))
  have h := phase_conditional_entropy_eq Λ ν (stdGaussian X) hKL
  have hfin : E≠⊤ := h.2.1
  have hC : E=ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
    rw [←h.2.2,ENNReal.ofReal_toReal hfin]
  have hI : (∫⁻ x,K x ∂Λ.fst)=E := by
    have he := klDiv_compProd_right (μ:=Λ.fst) (κ:=Λ.condKernel) (η:=Kernel.const X (stdGaussian X))
    rw [Λ.disintegrate Λ.condKernel,Measure.compProd_const] at he
    simpa only [K,E,Kernel.const_apply] using he.symm
  have hKM : Measurable K := by simpa only [K,Kernel.const_apply] using Kernel.measurable_klDiv Λ.condKernel (Kernel.const X (stdGaussian X))
  rw [←hC,←hI,←lintegral_const_mul _ hKM]
  apply lintegral_mono_ae
  filter_upwards [ae_lt_top hKM (hI.symm ▸ hfin)] with x hx
  let A' := C.obs t u j x
  have hA (k : Fin (C.w t u j).size) : Measurable (fun y=>A' y k) :=
    (render_continuous C.frame (reads C.p C.H d) C.p1 _).measurable.comp (measurable_const.prodMk measurable_id)
  have hw := whole_window (P x) v (normalized_unit C.p1 _ ζ) (amplitude_bound (norm_sq_bounds C.p1 C.H ζ).2 s)
    C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode w (C.gain ht u j) x A' hA hbase hx.ne
  refine Eq.trans_le (lintegral_congr_ae ?_) hw
  filter_upwards [ae_restrict_mem measurableSet_Icc (μ:=volume)] with p hp
  dsimp only [v,b,A']
  rw [physical_vector C.p1 ζ hs (hbase.trans hp.1)]
end
end ColdStartV13.VisitTerminalScheduled
#print axioms ColdStartV13.VisitTerminalScheduled.per_phase_row
