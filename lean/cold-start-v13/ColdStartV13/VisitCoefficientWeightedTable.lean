import ColdStartV13.VisitCoefficientMaterialBill
import ColdStartV13.VisitTerminalNativeFubini
/-! Jointly measurable cost of exactly the finite selected Hessian table;
only the continuous initial address is multiplied by t². -/
namespace ColdStartV13.VisitCoefficientWeightedTable
open MeasureTheory ProbabilityTheory Set Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.VisitCoefficientScheduledBank ColdStartV13.VisitTerminalSourceTable
open ColdStartV13.VisitTerminalNativeFubini ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitActualPathHessianPrice ColdStartV13.OuterTableColumns
open ColdStartV13.VisitPrecisionAverage ColdStartV13.ClockSurvivalTablePrice ColdStartV13.VisitLengthDensity
open scoped ENNReal
noncomputable section
variable {T J : Type*} [MeasurableSpace T] [Fintype J] {d : ℕ}
local notation "X" => Space d

def weighted (t : ℝ) (F : Option J→ℝ≥0∞) := (∑ j,F (some j))+ENNReal.ofReal (t^2)*F none

theorem weighted_mono (t : ℝ) (F G : Option J→ℝ≥0∞) (h : ∀j,F j≤G j) : weighted t F≤weighted t G :=
  add_le_add (sum_le_sum fun j _=> h (some j)) (mul_le_mul_right (h none) _)

theorem weighted_meas (t : ℝ) (f : Option J→T→ℝ≥0∞) (hf : ∀j,Measurable (f j)) :
    Measurable (fun a=>weighted t (fun j=>f j a)) :=
  (Finset.measurable_sum _ (fun i _=>hf (some i))).add (measurable_const.mul (hf none))

theorem integral (ρ : Measure T) (t : ℝ) (f : Option J→T→ℝ≥0∞) (hf : ∀j,Measurable (f j)) :
    (∫⁻ a,weighted t (fun j=>f j a) ∂ρ)=weighted t (fun j=>∫⁻ a,f j a ∂ρ) := by
  unfold weighted
  rw [lintegral_add_left (Finset.measurable_sum _ (fun i _=>hf (some i))),
    lintegral_finsetSum _ (fun i _=>hf (some i)),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

def billRows (C : Data d) (t : ℝ) (u : C.ClockChoice) (μ : Measure X) (x : X) (ζ : Reduction C.p C.H) (s p : ℝ) :=
  weighted t (rowCost C t u μ x ζ s p)

set_option maxHeartbeats 650000 in
theorem history (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) :
    (∫⁻ x,∫⁻ p,billRows C t u (Λ.condKernel x) x ζ s (max 10 p) ∂bracketMeasure C.L ∂Λ.fst)≤table C ht u Λ ζ s := by
  let : SFinite (bracketMeasure (C.L:ℝ)) := by unfold bracketMeasure;infer_instance
  let g := fun (j : C.Idx) (q : X×ℝ)=>rowCost C t u (Λ.condKernel q.1) q.1 ζ s (max 10 q.2) j
  have hm (j) : Measurable (g j) := by
    have h := rendered_initial C ht u Λ (Prod.fst : X×ℝ→X) measurable_fst ζ (fun _=>s) Prod.snd
      measurable_const measurable_snd j
    simpa only [clip_eq hs] using h
  have hi (x : X) : (∫⁻ p,billRows C t u (Λ.condKernel x) x ζ s (max 10 p) ∂bracketMeasure C.L)=
      weighted t (fun j=>∫⁻ p,g j (x,p) ∂bracketMeasure C.L) :=
    integral _ t (fun j p=>g j (x,p)) (fun j=>(hm j).comp (measurable_const.prodMk measurable_id))
  let hrow := fun (j : C.Idx) (x : X)=>∫⁻ p,g j (x,p) ∂bracketMeasure C.L
  have hrm (j : C.Idx) : Measurable (hrow j) := (hm j).lintegral_prod_right'
  have hp (j : C.Idx) : (∫⁻ x,hrow j x ∂Λ.fst)≤C.bank ht u Λ ζ j s := by
    exact per_row C ht u Λ ζ s hs j
  calc
    _ = ∫⁻ x,weighted t (fun j=>hrow j x) ∂Λ.fst := lintegral_congr hi
    _ = weighted t (fun j=>∫⁻ x,hrow j x ∂Λ.fst) := integral Λ.fst t hrow hrm
    _ ≤ weighted t (fun j=>C.bank ht u Λ ζ j s) := weighted_mono t _ _ hp
    _ = _ := rfl

theorem local_meas (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (x : T→X) (hx : Measurable x) (ζ : Reduction C.p C.H)
    (i : Fin (size C.p C.H)) (s θ p : T→ℝ) (hs : Measurable s) (hθ : Measurable θ) (hp : Measurable p) :
    Measurable (fun v=>billRows C t u (Λ.condKernel (x v)) (x v) (localChart ζ i (θ v)) (clip (1/16) (s v)) (max 10 (p v))) :=
  weighted_meas t _ (fun j=>rendered_local C ht u Λ x hx ζ i s θ p hs hθ hp j)

theorem initial_meas (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (x : T→X) (hx : Measurable x) (ζ : Reduction C.p C.H)
    (s p : T→ℝ) (hs : Measurable s) (hp : Measurable p) :
    Measurable (fun v=>billRows C t u (Λ.condKernel (x v)) (x v) ζ (clip (1/16) (s v)) (max 10 (p v))) :=
  weighted_meas t _ (fun j=>rendered_initial C ht u Λ x hx ζ s p hs hp j)
end
end ColdStartV13.VisitCoefficientWeightedTable
#print axioms ColdStartV13.VisitCoefficientWeightedTable.history
#print axioms ColdStartV13.VisitCoefficientWeightedTable.local_meas
