import ColdStartV13.VisitCoefficientRetainedRows
import ColdStartV13.VisitCoefficientLocalBareDirection
import ColdStartV13.VisitCoefficientLocalBareSmooth

namespace ColdStartV13.VisitCoefficientLocalBareReadback
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientNativeChartData ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientSourceAddresses
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientLocalBareDirection
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.VisitLocalOutputTableEnergy
open ColdStartV13.VisitLocalLagTableEnergy ColdStartV13.LocalResidualNodes ColdStartV13.LocalZeroGainBlock
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitCoefficientChartAddresses
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Both local energy pieces are literally the already selected
clock bank: all local cube entries and, when present, the actual
scaled output. There is no exceptional external covariance input. -/
theorem local_readbacks (C : Data d) (t : ℝ) (u : C.ClockChoice)
    (i : Root C.p) (a : Prefix C.p C.H) (x : X)
    (y : ArraySpace (Total C.p C.H+1) d) (v : X) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let T := chart C.frame r x i.val l j
    let W := marksCLM d (T y)
    let x' := center C.frame x i.val l y
    let μ := gibbs (scaledPotential C.U C.a)
    tableEnergy μ C.frame hr.1 hr.2 x' W v = (∑ k,row C t u x (grid C i a k) y v) ∧
      outputEnergy μ C.frame hr.1 hr.2 x' (u i a) W v = row C t u x (output C i a) y v := by
  intro l r hr j T W x' μ
  obtain ⟨hX,hW,hG⟩ := VisitCoefficientNativeChartData.state C.frame r x i.val l j y
  obtain ⟨_,hwn,hgn⟩ := (VisitCoefficientChartAddresses.synchronized (d:=d) i a).choose_spec
  have hw : W.fst=(reads C.p C.H d).W (nodePath i.val l) (keep y) := by
    change projectBlock (some false) (T y)=_
    rw [hW,hwn]
    rfl
  have hg : W.snd=(reads C.p C.H d).G (nodePath i.val l) (keep y) := by
    change projectBlock (some true) (T y)=_
    rw [hG,hgn]
    rfl
  have hraw : WithLp.ofLp W=((reads C.p C.H d).W (nodePath i.val l) (keep y),
      (reads C.p C.H d).G (nodePath i.val l) (keep y)) := Prod.ext hw hg
  constructor
  · have h := cube_row C t u i a x y v
    change tableEnergy μ C.frame hr.1 hr.2 x' W v = _
    rw [←h]
    change (∑ k,smoothHessian μ (r*scale C.p (C.q^2) C.L k)
      (C.frame.localSolve r hr.1 hr.2 x' W.fst W.snd k) v v)=_
    apply sum_congr rfl
    intro k _
    have hcen : r • projectBlock none (T y) = x' := by
      rw [hX,smul_smul,mul_inv_cancel₀ hr.1.ne',one_smul]
    change smoothHessian μ (r*scale C.p (C.q^2) C.L k) (C.frame.localSolve r hr.1 hr.2 x' W.fst W.snd k) v v =
      smoothHessian μ (r*scale C.p (C.q^2) C.L k)
        (C.frame.localSolve r hr.1 hr.2 (r • projectBlock none (T y))
          (projectBlock (some false) (T y)) (projectBlock (some true) (T y)) k) v v
    rw [hcen]
    rfl
  · obtain ⟨hR,hread⟩ := output_at C t u i a x (keep y)
    unfold row outputEnergy outputCentre
    dsimp only
    rw [hR,hread,hraw]
    rfl

#print axioms local_readbacks
end
end ColdStartV13.VisitCoefficientLocalBareReadback
