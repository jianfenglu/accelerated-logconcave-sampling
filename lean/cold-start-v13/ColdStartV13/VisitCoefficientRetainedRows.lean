import ColdStartV13.VisitCoefficientConcreteMatrices
import ColdStartV13.VisitTerminalSourceTable
/-! Native per-observation price at fixed previous state, length and
precision, before any averaging, on the actual full moving source law. -/
namespace ColdStartV13.VisitCoefficientRetainedRows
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
open scoped ENNReal
noncomputable section
variable {p H d : ℕ}
local notation "X" => Space d

def nodeSlot (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) : Fin (size C.p C.H) :=
  (synchronized (d:=d) i a).choose
theorem slot_at (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) :
    ((physicalWeights C.p C.H).get (nodeSlot C i a)).1=nodePath i.val (List.ofFn a.2) :=
  (synchronized (d:=d) i a).choose_spec.1

def row (C : Data d) (t : ℝ) (u : C.ClockChoice) (x : X) (n : C.Idx) (y : ArraySpace (Total C.p C.H+1) d) (v : X) :=
  let w := (C.w t u n).d
  smoothHessian (gibbs (scaledPotential C.U C.a)) (pathRadius w) (pathRead x w (C.obs t u n x) (keep y)) v v

theorem nonneg (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice) (x : X) (n : C.Idx)
    (y : ArraySpace (Total C.p C.H+1) d) (v : X) : 0≤row C t u x n y v := by
  have h := C.gain ht u n
  have h₀ : 0≤∑ k,((C.w t u n).d k)^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  apply VisitCoefficientMarkReadback.hessian
  · exact Real.sqrt_pos.mpr (sub_pos.mpr h)
  · exact Real.sqrt_le_one.mpr (by linarith)

theorem root_row (C : Data d) (t : ℝ) (u : C.ClockChoice) (i : Root C.p)
    (x : X) (y : ArraySpace (Total C.p C.H+1) d) (v : X) :
    row C t u x (root C i) y v=smoothHessian (gibbs (scaledPotential C.U C.a)) (rootRadius C.p i.val)
      (C.frame.rootSolve x ((reads C.p C.H d).Z (keep y)) i.val) v v := by
  simp only [row,(root_at C t u i x (keep y)).1,(root_at C t u i x (keep y)).2]

theorem prefix_row (C : Data d) (t : ℝ) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (x : X) (y : ArraySpace (Total C.p C.H+1) d) (v : X) :
    row C t u x (prefixAddr C i a) y v=smoothHessian (gibbs (scaledPotential C.U C.a))
      (radius C.q i.val (List.ofFn a.2)) (center C.frame x i.val (List.ofFn a.2) y) v v := by
  simp only [row,(prefix_at C t u i a x (keep y)).1,(prefix_at C t u i a x (keep y )).2,VisitCoefficientFreshPhysicalCenter.center]

theorem cube_row (C : Data d) (t : ℝ) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (x : X) (y : ArraySpace (Total C.p C.H+1) d) (v : X) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let T := chart C.frame r x i.val l (nodeSlot C i a)
    cube C hr.1 hr.2 (T y) v=∑ k,row C t u x (grid C i a k) y v := by
  intro l r hr T
  obtain ⟨_,hw,hg⟩ := (synchronized (d:=d) i a).choose_spec
  obtain ⟨hz,hW,hG⟩ := VisitCoefficientNativeChartData.state C.frame r x i.val l (nodeSlot C i a) y
  have hc : r • projectBlock none (T y)=center C.frame x i.val l y := by
    rw [hz,smul_smul,mul_inv_cancel₀ hr.1.ne',one_smul]
  apply Finset.sum_congr rfl;intro k _
  dsimp only [row]
  rw [(grid_at C t u i a k x (keep y)).1,(grid_at C t u i a k x (keep y)).2]
  dsimp only [inputs]
  rw [hW,hG,hc]
  change smoothHessian _ _ (C.frame.localSolve r hr.1 hr.2 _ _ _ k) v v=smoothHessian _ _
    (C.frame.localSolve r hr.1 hr.2 _ ((reads C.p C.H d).W (nodePath i.val (List.ofFn a.2)) (keep y))
      ((reads C.p C.H d).G (nodePath i.val (List.ofFn a.2)) (keep y)) k) v v
  rw [congrArg (fun f : C.Y→L[ℝ]X=>f (keep y)) hw,congrArg (fun f : C.Y→L[ℝ]X=>f (keep y)) hg]
  rfl

theorem native_cost (C : Data d) (t : ℝ) (u : C.ClockChoice) (μ : Measure X) (x : X) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (n : C.Idx) :
    let β := VisitCoefficientJointHessianPrice.gain p
    let e := full β (retained C.p C.H ζ s)
    let Vb := fun y k=>column μ β (normalizedRead β e y) k
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y,∑ k,ENNReal.ofReal (row C t u x n y (Vb y k)) ∂law)=rowCost C t u μ x ζ s p n := by
  intro β e Vb law
  dsimp only [rowCost,rowPrice]
  rw [physical_vector C.p1 ζ hs hp]
  rfl
end
end ColdStartV13.VisitCoefficientRetainedRows
#print axioms ColdStartV13.VisitCoefficientRetainedRows.cube_row
#print axioms ColdStartV13.VisitCoefficientRetainedRows.native_cost
