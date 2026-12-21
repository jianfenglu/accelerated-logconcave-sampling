import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitCoefficientActiveBudget
import ColdStartV13.VisitStackPureInitialRowPrice
import ColdStartV13.V0808InitialNativePhysicalGeometry
import ColdStartV13.VisitTerminalScheduledBorel
import ColdStartV13.V0808InitialHEBGramFixed

/-! Same-law payment for the initial Gram part of the augmented
curvature. The native table bill contains the true score column at
index none and the nonnegative Q columns; discard the latter without
changing the retained array, precision, or original root centers. -/
namespace ColdStartV13.V0808InitialHEBGramIntegral
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.ClockScheduledTableAddresses (Root Discrete)
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitCoefficientSourceAddresses (root)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientJointFramePrice (column)
open ColdStartV13.VisitCoefficientInitialMaterial (initialT states)
open ColdStartV13.VisitCoefficientConcreteInitial (energy energy_nonneg)
open ColdStartV13.VisitCoefficientActiveBudget (initial)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram initialGram_read)
open ColdStartV13.V0808InitialNativePrior (prior)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.ImplicitRowBlockLift (projectBlock)
open ColdStartV13.VisitTerminalSourceTable (rowCost)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

open ColdStartV13.V0808InitialHEBGramFixed (clip rootBill fixed)

private theorem double_integral_measurable {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure B) (ν : Measure C) [SFinite μ] [SFinite ν]
    (F : A × (B × C) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun a => ∫⁻ b, ∫⁻ c, F (a, (b, c)) ∂ν ∂μ) := by
  let Q : (A × B) × C → A × (B × C) := fun z => (z.1.1, (z.1.2, z.2))
  have hQ : Measurable Q :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hFQ : Measurable (F ∘ Q) := hF.comp hQ
  have inner : Measurable (fun ab : A × B => ∫⁻ c, F (ab.1, (ab.2, c)) ∂ν) :=
    Measurable.lintegral_prod_right' (ν := ν) hFQ
  exact Measurable.lintegral_prod_right' (ν := μ) inner

private theorem row_meas (C : Data d) (u : C.ClockChoice) (ζ : Reduction C.p C.H)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (i : Root C.p) :
    Measurable (fun q : ℝ×(X×ℝ)=>rowCost C 0 u (Λ.condKernel q.2.1) q.2.1 ζ
      (clip q.1) (max 10 q.2.2) (root C i)) := by
  let S := ℝ×(X×ℝ)
  let K : Kernel S X := Λ.condKernel.comap (fun q=>q.2.1) measurable_snd.fst
  have hc (s : ℝ) : clip s∈Set.Icc (0:ℝ) (1/16) :=
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
  have hm : Measurable (fun q : S=>clip q.1) :=
    measurable_const.max (measurable_fst.min measurable_const)
  have h := VisitTerminalScheduledBorel.scheduled_joint C (by norm_num : (0:ℝ)∈Set.Icc 0 (1/2)) u
    K (fun q=>q.2.1) measurable_snd.fst (fun _=>ζ) (fun q=>clip q.1)
    (fun q=>max 10 q.2.2) (fun q=>hc q.1) (fun _=>le_max_left 10 _)
    (measurable_const.max measurable_snd.snd) (fun i=>by
      change Measurable (fun q : S=>clip q.1 * ColdStartV13.ClockScheduledRetainedColumn.bare C.p C.H ζ i)
      exact hm.mul_const _) (root C i)
  simpa only [K,Kernel.comap_apply] using h

theorem bill_meas (C : Data d) (u : C.ClockChoice) (ζ : Reduction C.p C.H)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] :
    Measurable (rootBill C u ζ Λ) := by
  let : SFinite (bracketMeasure C.L) := by unfold bracketMeasure; infer_instance
  let F (i : Root C.p) (q : ℝ×(X×ℝ)) : ℝ≥0∞ :=
    rowCost C 0 u (Λ.condKernel q.2.1) q.2.1 ζ (clip q.1) (max 10 q.2.2) (root C i)
  have hf (i : Root C.p) : Measurable (F i) := row_meas C u ζ Λ i
  change Measurable (fun s => ∑ i : Root C.p, ∫⁻ x, ∫⁻ p, F i (s, (x,p)) ∂bracketMeasure C.L ∂Λ.fst)
  exact Finset.measurable_sum _ (fun i _ => double_integral_measurable Λ.fst (bracketMeasure C.L) (F i) (hf i))

set_option maxHeartbeats 500000 in
theorem actual (C : Data d) (u : C.ClockChoice) (ζ : Reduction C.p C.H)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] {s : ℝ} (hs : s∈Set.Icc (0:ℝ) (1/16)) :
    let β := fun p : ℝ=>gain (max 10 p)
    let e := fun p=>full (β p) (retained C.p C.H ζ s)
    (∫⁻ x,∫⁻ p,∫⁻ y,let v := z (Λ.condKernel x) (β p) (normalizedRead (β p) (e p) y)
      ENNReal.ofReal (initialGram C.frame (prior C)
        (x,readBlock ((0:Fin (Total C.p C.H)).castSucc) y) v v)
      ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β p) (e p)) (β p)).fst
      ∂bracketMeasure C.L ∂Λ.fst)≤rootBill C u ζ Λ s := by
  intro β e
  let : SFinite (bracketMeasure C.L) := by unfold bracketMeasure; infer_instance
  let g (i : Root C.p) (q : ℝ × (X × ℝ)) : ℝ≥0∞ :=
    rowCost C 0 u (Λ.condKernel q.2.1) q.2.1 ζ (clip q.1) (max 10 q.2.2) (root C i)
  let Q (q : X × ℝ) : ℝ × (X × ℝ) := (s,q)
  let f (i : Root C.p) : X × ℝ → ℝ≥0∞ := g i ∘ Q
  have hQ : Measurable Q := measurable_const.prodMk measurable_id
  have hG (i : Root C.p) : Measurable (g i) := row_meas C u ζ Λ i
  have hF (i : Root C.p) : Measurable (f i) := (hG i).comp hQ
  have hs' : clip s=s := by unfold clip; rw [min_eq_left hs.2,max_eq_right hs.1]
  have hp (x : X) :
      (∫⁻ p,∑ i,f i (x,p) ∂bracketMeasure C.L)=∑ i,∫⁻ p,f i (x,p) ∂bracketMeasure C.L :=
    by
      have hpair : Measurable (fun p : ℝ => (x,p)) :=
        measurable_const.prodMk measurable_id
      exact lintegral_finsetSum (μ := bracketMeasure C.L)
        (f := fun i p => f i (x,p)) Finset.univ (fun i _ => (hF i).comp hpair)
  calc
    _ ≤ ∫⁻ x,∫⁻ p,∑ i,f i (x,p) ∂bracketMeasure C.L ∂Λ.fst := by
      apply lintegral_mono
      intro x
      apply lintegral_mono
      intro p
      simpa only [f,g,Q,Function.comp_apply,hs'] using fixed C (by norm_num : (0:ℝ)∈Set.Icc 0 (1/2)) u
        (Λ.condKernel x) x ζ hs (le_max_left 10 p)
    _ = _ := by
      simp_rw [hp]
      change (∫⁻ x, ∑ i : Root C.p, ∫⁻ p, f i (x,p) ∂bracketMeasure C.L ∂Λ.fst) =
        ∑ i : Root C.p, ∫⁻ x, ∫⁻ p, f i (x,p) ∂bracketMeasure C.L ∂Λ.fst
      exact lintegral_finsetSum (μ := Λ.fst)
        (f := fun i x => ∫⁻ p, f i (x,p) ∂bracketMeasure C.L) Finset.univ
        (fun i _ => Measurable.lintegral_prod_right' (ν := bracketMeasure C.L) (hF i))

end
end ColdStartV13.V0808InitialHEBGramIntegral
#assert_standard_axioms ColdStartV13.V0808InitialHEBGramIntegral.actual
#assert_standard_axioms ColdStartV13.V0808InitialHEBGramIntegral.bill_meas
#print axioms ColdStartV13.V0808InitialHEBGramIntegral.actual
#print axioms ColdStartV13.V0808InitialHEBGramIntegral.bill_meas
