import ColdStartV13.VisitCoefficientSliceBudget
import ColdStartV13.VisitTerminalScheduledBorel
import ColdStartV13.VisitMeanForceSourceWeak
import ColdStartV13.VisitMixedBracketTail

/-! The original fixed-length all-discrete table, with exact native
source law, conditional center integration, and bracket precision.
No measurable family of couplings enters this positive bill. -/
namespace ColdStartV13.VisitMeanForceTableSliceBudget
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientJointFramePrice
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitMeanForceSourceWeak (rawLaw)
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.OuterTableColumns
open ColdStartV13.VisitTerminalSourceTable ColdStartV13.VisitCoefficientScheduledBank
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def cost (C : Data d) (t : ℝ) (u : C.ClockChoice) (ζ : Reduction C.p C.H)
    (μ : Measure X) (x : X) (s p : ℝ) : ℝ≥0∞ :=
  let β := gain p
  let e := full β (retained C.p C.H ζ s)
  ∫⁻ y, ENNReal.ofReal (∑ k,∑ j : Discrete C.p C.H,
    VisitCoefficientRetainedRows.row C t u x (some j) y (column μ β (normalizedRead β e y) k)) ∂rawLaw μ β e

theorem row_joint (C : Data d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (ζ : Reduction C.p C.H) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) (1/16)) (j : Discrete C.p C.H) :
    Measurable (fun q : X×ℝ =>
      rowCost C t u (Λ.condKernel q.1) q.1 ζ s (max 10 q.2) (some j)) := by
  let K : Kernel (X×ℝ) X := Λ.condKernel.comap Prod.fst measurable_fst
  have h := VisitTerminalScheduledBorel.scheduled_joint C ht u K Prod.fst measurable_fst
    (fun _=>ζ) (fun _=>s) (fun q=>max 10 q.2) (fun _=>hs) (fun _=>le_max_left 10 _)
    (measurable_const.max measurable_snd) (fun _=>measurable_const) (some j)
  simpa only [K,Kernel.comap_apply] using h

theorem sum_integrals {A B J : Type*} [MeasurableSpace A] [MeasurableSpace B] [Fintype J]
    (μ : Measure A) (ν : Measure B) [SFinite ν] (F : J→A×B→ℝ≥0∞)
    (hF : ∀j,Measurable (F j)) :
    (∫⁻ a, ∫⁻ b, ∑j,F j (a,b) ∂ν ∂μ) =
      ∑j,∫⁻ a,∫⁻ b,F j (a,b) ∂ν ∂μ := by
  classical
  have hAt (a : A) : (∫⁻ b,∑j,F j (a,b) ∂ν) = ∑j,∫⁻ b,F j (a,b) ∂ν := by
    have hm (j : J) : Measurable (fun b : B=>F j (a,b)) :=
      (hF j).comp (measurable_const.prodMk measurable_id)
    exact lintegral_finsetSum Finset.univ (fun j _=>hm j)
  simp_rw [hAt]
  exact lintegral_finsetSum Finset.univ (fun j _=>(hF j).lintegral_prod_right')

theorem actual (C : Data d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (ζ : Reduction C.p C.H) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) (1/16)) :
    (∫⁻x,∫⁻p,cost C t u ζ (Λ.condKernel x) x s (max 10 p) ∂bracketMeasure C.L ∂Λ.fst) ≤
      ∑ j : Discrete C.p C.H, C.bank ht u Λ ζ (some j) s := by
  classical
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let F := fun (j : Discrete C.p C.H) (q : X×ℝ) =>
    rowCost C t u (Λ.condKernel q.1) q.1 ζ s (max 10 q.2) (some j)
  have hF (j : Discrete C.p C.H) : Measurable (F j) := row_joint C ht u ζ Λ hs j
  calc
    _ = ∫⁻x,∫⁻p,∑ j,F j (x,p) ∂bracketMeasure C.L ∂Λ.fst := by
      apply lintegral_congr; intro x
      apply lintegral_congr; intro p
      exact VisitCoefficientSliceBudget.family C ht u (Λ.condKernel x) x ζ hs (le_max_left 10 p) some
    _ = ∑ j,∫⁻x,∫⁻p,F j (x,p) ∂bracketMeasure C.L ∂Λ.fst :=
      sum_integrals Λ.fst (bracketMeasure C.L) F hF
    _ ≤ _ := Finset.sum_le_sum (fun j _=>per_row C ht u Λ ζ s hs (some j))

end
end ColdStartV13.VisitMeanForceTableSliceBudget
#print axioms ColdStartV13.VisitMeanForceTableSliceBudget.actual
