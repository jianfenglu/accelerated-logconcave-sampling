import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectNativeKernel
import ColdStartV13.VisitLengthDensity
import ColdStartV13.OuterTableColumns
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Exact positive half-clock measure and its disintegration over true time, length,
history position and precision. The rectangle order here agrees with the physical tape. -/
namespace ColdStartV13.V0808DirectNativeWindow
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.V0808DirectNativeKernel (Param β e)
open ColdStartV13.VisitLengthDensity ColdStartV13.OuterTableColumns
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)

abbrev Tape (C : Data d) := (ℝ×Param d)×ArraySpace (Total C.p C.H+1) d

def external (C : Data d) (step : ℕ) (Λ : Measure (X×X)) : Measure (ℝ×Param d) :=
  (volume.restrict I).prod (((law d step).prod Λ.fst).prod (bracketMeasure C.L))

theorem actual (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) :
    ∃ M : Measure (Tape C), ∀ F : Tape C→ℝ≥0∞, Measurable F →
      (∫⁻ y,F y ∂M)=
        ∫⁻ t in I, ∫⁻ r, ∫⁻ x, ∫⁻ w,
          (let u : Param d := ((r,x),w)
           ∫⁻ y,F ((t,u),y) ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β u) (e C ζ u)) (β u)).fst)
          ∂bracketMeasure C.L ∂Λ.fst ∂law d step := by
  let T : Measure ℝ := volume.restrict I
  let L := law d step
  let P := bracketMeasure (C.L:ℝ)
  let : SFinite P := by unfold P bracketMeasure; infer_instance
  let : IsFiniteMeasure T :=
    ⟨by unfold T; rw [Measure.restrict_apply_univ,Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let : SFinite L := by unfold L; infer_instance
  let : SFinite (external C step Λ) := by
    change SFinite (T.prod ((L.prod Λ.fst).prod P))
    infer_instance
  obtain ⟨J,hJ,hJlaw⟩ := V0808DirectNativeKernel.actual C Λ ζ
  let : IsMarkovKernel J := hJ
  let K : Kernel (ℝ×Param d) (ArraySpace (Total C.p C.H+1) d) :=
    J.comap Prod.snd measurable_snd
  let M := (external C step Λ) ⊗ₘ K
  refine ⟨M,?_⟩
  intro F hF
  let H : ℝ×Param d→ℝ≥0∞ := fun q=>∫⁻ y,F (q,y) ∂K q
  have hH : Measurable H := hF.lintegral_kernel_prod_right'
  change (∫⁻ y,F y ∂M)=_
  rw [show M=(external C step Λ) ⊗ₘ K from rfl,Measure.lintegral_compProd hF]
  change (∫⁻ q,H q ∂T.prod ((L.prod Λ.fst).prod P))=_
  rw [lintegral_prod _ hH.aemeasurable]
  apply lintegral_congr
  intro t
  have hHt : Measurable (fun u : Param d=>H (t,u)) := hH.comp
    (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hHt.aemeasurable]
  rw [lintegral_prod _ hHt.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr; intro r
  apply lintegral_congr; intro x
  apply lintegral_congr; intro w
  change (∫⁻ y,F ((t,((r,x),w)),y) ∂K (t,((r,x),w)))=_
  rw [show K (t,((r,x),w))=J ((r,x),w) from Kernel.comap_apply _ _ _]
  exact congrArg (fun N : Measure (ArraySpace (Total C.p C.H+1) d)=>
    ∫⁻ y,F ((t,((r,x),w)),y) ∂N) (hJlaw ((r,x),w))

def Shared (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (M : Measure (Tape C)) : Prop :=
  ∀ F : Tape C→ℝ≥0∞, Measurable F →
    (∫⁻ y,F y ∂M)=
      ∫⁻ t in I,∫⁻ r,∫⁻ x,∫⁻ w,
        (let u : Param d := ((r,x),w)
         ∫⁻ y,F ((t,u),y) ∂(sourceRetainedJoint (Λ.condKernel x)
           (axis (β u) (e C ζ u)) (β u)).fst)
        ∂bracketMeasure C.L ∂Λ.fst ∂law d step

theorem shared (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) : ∃ M : Measure (Tape C), Shared C step Λ ζ M :=
  actual C step Λ ζ

end
end ColdStartV13.V0808DirectNativeWindow

#assert_standard_axioms ColdStartV13.V0808DirectNativeWindow.actual
#print axioms ColdStartV13.V0808DirectNativeWindow.actual
#assert_standard_axioms ColdStartV13.V0808DirectNativeWindow.shared
#print axioms ColdStartV13.V0808DirectNativeWindow.shared
