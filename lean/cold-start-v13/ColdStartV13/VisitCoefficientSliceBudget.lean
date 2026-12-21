import ColdStartV13.VisitCoefficientRetainedRows
import ColdStartV13.VisitCoefficientConcreteInitial
/-! Exact finite family of true Hessian addresses versus native full-array
cost, before any KL or Fubini bound. -/
namespace ColdStartV13.VisitCoefficientSliceBudget
open Set MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientSourceAddresses
open ColdStartV13.VisitProjectionSupport ColdStartV13.VisitProjectionWeights ColdStartV13.VisitProjectionCache
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitActualPathHessianPrice ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature ColdStartV13.VisitCoefficientConcreteMatrices
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientJointFramePrice
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitTerminalSourceTable ColdStartV13.VisitCoefficientChartAddresses
open ColdStartV13.VisitCoefficientScheduledBank ColdStartV13.VisitActualPathPriceExternal
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.OuterTableColumns
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientConcreteInitial
open ColdStartV13.VisitCoefficientInitialMaterial ColdStartV13.VisitInitialFejerSupport
open scoped ENNReal
noncomputable section
variable {p H d : ℕ}
local notation "X" => Space d

theorem one_cont (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice) (x : X) (n : C.Idx)
    (f : ArraySpace (Total C.p C.H+1) d→X) (hf : Continuous f) :
    Continuous (fun y=>VisitCoefficientRetainedRows.row C t u x n y (f y)) := by
  let w := (C.w t u n).d
  let V := pathPotential C.U C.a w
  let v := fun y=>pathRead x w (C.obs t u n x) (keep y)
  have harg (k : Fin (C.w t u n).size) : Continuous (fun y=>C.obs t u n x (keep y) k) :=
    (render_continuous C.frame (reads C.p C.H d) C.p1 _).comp (continuous_const.prodMk keep.continuous)
  have hv : Continuous v := continuous_const.add (continuous_finsetSum _ (fun k _=>(continuous_const (y:=w k)).smul (harg k)))
  have h₂ : Continuous (fderiv ℝ (fderiv ℝ V)) :=
    ((C.reg ht u n).fderiv_right (m:=1) (by norm_num)).continuous_fderiv (by norm_num)
  exact ((h₂.comp hv).clm_apply hf).clm_apply hf

theorem family {J : Type} [Fintype J] (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (n : J→C.Idx) :
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let Vb := fun y k=>column μ β (normalizedRead β e y) k
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y,ENNReal.ofReal (∑ k,∑ i,VisitCoefficientRetainedRows.row C t u x (n i) y (Vb y k)) ∂law)=
      ∑ i,rowCost C t u μ x ζ s p (n i) := by
  intro β e Vb law
  have hβ : β^2<1 := by
    change (Real.sqrt (p/(1+p)))^2<1
    rw [Real.sq_sqrt (by apply div_nonneg <;> linarith),div_lt_one₀ (by linarith)];linarith
  let g := fun j (k : Option (Fin (Module.finrank ℝ X))) (y : ArraySpace (Total C.p C.H+1) d)=>
    VisitCoefficientRetainedRows.row C t u x (n j) y (Vb y k)
  have hn (j k y) : 0≤g j k y := VisitCoefficientRetainedRows.nonneg C ht u x _ y _
  have hg (j k) : Continuous (g j k) := one_cont C ht u x (n j) _ ((column_cont μ hβ k).comp (normalizedRead β e).continuous)
  calc
    _ = ∫⁻ y,∑ i,∑ k,ENNReal.ofReal (g i k y) ∂law := by
      apply lintegral_congr;intro y
      rw [Finset.sum_comm,ENNReal.ofReal_sum_of_nonneg (fun i _=>Finset.sum_nonneg (fun k _=>hn i k y))]
      apply Finset.sum_congr rfl;intro i _
      exact ENNReal.ofReal_sum_of_nonneg (fun k _=>hn i k y)
    _ = ∑ i,∫⁻ y,∑ k,ENNReal.ofReal (g i k y) ∂law := lintegral_finsetSum _
      (fun j _=>Finset.measurable_sum _ (fun k _=>(hg j k).measurable.ennreal_ofReal))
    _ = _ := Finset.sum_congr rfl (fun i _=>native_cost C t u μ x ζ hs hp _)

theorem initial_energy (C : Data d) (t : ℝ) (u : C.ClockChoice) (x : X) (y : ArraySpace (Total C.p C.H+1) d) (v : X) :
    energy C (initialT C.p C.H d x y) v=∑ i : Root C.p,VisitCoefficientRetainedRows.row C t u x (root C i) y v := by
  obtain ⟨hx,hz⟩ := states C.p C.H d x y
  simp only [energy,hx,hz,root_row]
  apply Finset.sum_subtype (activeRoots C.p)
  intro n
  simp [activeRoots]
end
end ColdStartV13.VisitCoefficientSliceBudget
#print axioms ColdStartV13.VisitCoefficientSliceBudget.family
#print axioms ColdStartV13.VisitCoefficientSliceBudget.initial_energy
