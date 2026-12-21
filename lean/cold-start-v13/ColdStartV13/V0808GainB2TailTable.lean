import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitCoefficientWeightedTable
import ColdStartV13.VisitTerminalNativeOrigin
import ColdStartV13.VisitTerminalPhaseBudget

/-! The original selected table has an integrated budget on the two endpoint windows. -/
namespace ColdStartV13.V0808GainB2TailTable
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitArrayConditioning (Space)
open VisitCoefficientWeightedTable (billRows)
open VisitTerminalSourceTable (rowCost)
open VisitTerminalCharts (clip_eq)
open VisitPrecisionAverage (endPoint)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem window (D : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : D.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ : Reduction D.p D.H)
    {s a : ℝ} (hs : s∈Icc 0 (1/16)) (ha : 10≤a) (hmax : a≤endPoint D.L+6) :
    (∫⁻ p in Icc a (a+1),∫⁻ x,billRows D t u (Λ.condKernel x) x ζ s (max 10 p) ∂Λ.fst)≤
      Data.excess Λ ν := by
  let T := (volume : Measure ℝ).restrict (Icc a (a+1))
  let g : X×ℝ→ℝ≥0∞ := fun w=>billRows D t u (Λ.condKernel w.1) w.1 ζ s (max 10 w.2)
  have mg : Measurable g := by
    simpa only [g,clip_eq hs] using VisitCoefficientWeightedTable.initial_meas D ht u Λ
      (Prod.fst : X×ℝ→X) measurable_fst ζ (fun _=>s) Prod.snd measurable_const measurable_snd
  change (∫⁻ p,∫⁻ x,g (x,p) ∂Λ.fst ∂T)≤_
  rw [←lintegral_prod_symm (μ:=Λ.fst) (ν:=T) g mg.aemeasurable,
    lintegral_prod (μ:=Λ.fst) (ν:=T) g mg.aemeasurable]
  have hBound (x : X) (hx : klDiv (Λ.condKernel x) (stdGaussian X)≠⊤) :
      (∫⁻ p,g (x,p) ∂T)≤klDiv (Λ.condKernel x) (stdGaussian X) := by
    let R := fun (j : D.Idx) (p : ℝ)=>rowCost D t u (Λ.condKernel x) x ζ s (max 10 p) j
    have mR (j : D.Idx) : Measurable (R j) := by
      simpa only [R,clip_eq hs,id_eq] using VisitTerminalNativeFubini.rendered_initial D ht u Λ
        (fun _ : ℝ=>x) measurable_const ζ (fun _=>s) id measurable_const measurable_id j
    calc
      _≤∫⁻ p,∑ j : D.Idx,R j p ∂T := lintegral_mono (fun p=>
        VisitTerminalCrudeBill.weight_le (fun j=>R j p) ht)
      _=∑ j : D.Idx,∫⁻ p,R j p ∂T := lintegral_finsetSum _ (fun j _=>mR j)
      _=∑ j : D.Idx,∫⁻ p in Icc a (a+1),rowCost D t u (Λ.condKernel x) x ζ s p j := by
        apply Finset.sum_congr rfl; intro j _; apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc (μ:=volume)] with p hp
        simp only [R,max_eq_right (ha.trans hp.1)]
      _≤_ := VisitTerminalSourceTable.source_window D ht u (Λ.condKernel x) hx x ζ s hs ha hmax
  have h := VisitTerminalPhaseBudget.phase Λ ν hKL (fun x=>∫⁻ p,g (x,p) ∂T)
    (fun _=>0) 1 (ae_of_all _ (fun x hx=>by simpa only [mul_zero,zero_add,one_mul] using hBound x hx))
  simpa only [lintegral_zero,mul_zero,zero_add,one_mul,Data.excess] using h

theorem endpoint (D : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : D.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ : Reduction D.p D.H)
    {s : ℝ} (hs : s∈Icc 0 (1/16)) :
    let P := endPoint D.L
    (∫⁻ p in Ioc P (P+2),∫⁻ x,billRows D t u (Λ.condKernel x) x ζ s (max 10 p) ∂Λ.fst)≤
      2*Data.excess Λ ν := by
  intro P
  have hP : 10≤P := by dsimp [P,endPoint]; linarith [show (0:ℝ)≤D.L by positivity]
  have hun : Ioc P (P+2)=Ioc P (P+1) ∪ Ioc (P+1) (P+1+1) := by
    rw [Ioc_union_Ioc_eq_Ioc (by linarith : P≤P+1) (by linarith : P+1≤P+1+1)]
    rw [show P+1+1=P+2 by ring]
  rw [hun,lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  simp only [restrict_Ioc_eq_restrict_Icc]
  rw [two_mul]
  exact add_le_add (window D ht u Λ ν hKL ζ hs hP (by dsimp [P]; linarith))
    (window D ht u Λ ν hKL ζ hs (by linarith) (by dsimp [P]; linarith))

end
end ColdStartV13.V0808GainB2TailTable
#assert_standard_axioms ColdStartV13.V0808GainB2TailTable.endpoint
#print axioms ColdStartV13.V0808GainB2TailTable.endpoint
