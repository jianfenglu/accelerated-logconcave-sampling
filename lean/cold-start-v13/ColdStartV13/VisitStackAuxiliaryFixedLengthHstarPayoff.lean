import ColdStartV13.VisitCoefficientRetainedRows
import ColdStartV13.VisitCoefficientWeightedTable
import ColdStartV13.VisitStackAuxiliaryFixedLengthColumn

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total direction normFactor reads)
open ColdStartV13.ClockScheduledPathRenderer (amplitude render_continuous)
open ColdStartV13.VisitCoefficientReadJets (z z_C1 normalizedRead)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitCoefficientRetainedRows (row)
open ColdStartV13.VisitCoefficientJointHessianPrice (rowPrice gain)
open ColdStartV13.VisitCoefficientJointFramePrice (column)
open ColdStartV13.VisitCoefficientScheduledBank (physical_vector)
open ColdStartV13.VisitCoefficientWeightedTable (weighted integral billRows)
open ColdStartV13.VisitTerminalSourceTable (rowCost)
open ColdStartV13.VisitCoefficientSplitArray (keep)
open ColdStartV13.VisitActualPathHessianPrice (pathPotential pathRadius pathRead pathFrame path_potential_regular)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot_continuous hessianRoot_inner hessianRoot_adjoint)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitSparePhysical (precisionGain)
open scoped ENNReal ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "N" => Fin (Module.finrank ℝ X)

def readMark (C : Data d) (μ : Measure X) (ζ : Reduction C.p C.H) (s p : ℝ)
    (y : ArraySpace (Total C.p C.H+1) d) : X :=
  z μ (precisionGain p) (normalizedRead (precisionGain p) (full (precisionGain p) (retained C.p C.H ζ s)) y)

def markRow (C : Data d) (t : ℝ) (u : C.ClockChoice) (μ : Measure X)
    (x : X) (ζ : Reduction C.p C.H) (s p : ℝ) (j : C.Idx)
    (y : ArraySpace (Total C.p C.H+1) d) : ℝ≥0∞ :=
  ENNReal.ofReal (row C t u x j y (readMark C μ ζ s p y))

/-- The exact original discrete H* score slot, with the momentum read on
the same wide tape. No Q slot is needed for this measurability argument. -/
theorem measurable_row (C : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hp : 10≤p) (j : C.Idx) :
    Measurable (markRow C t u μ x ζ s p j) := by
  let Y := ArraySpace (Total C.p C.H+1) d
  let β := precisionGain p
  let w := (C.w t u j).d
  let V := pathPotential C.U C.a w
  let hV := (path_potential_regular C.hk C.pars.1 (C.gain ht u j) C.hU C.hsc C.hlip C.x₀ C.hmode).1
  let B := pathFrame C.U C.a w hV x (C.obs t u j x)
  have hPSD (v z : X) : 0≤fderiv ℝ (fderiv ℝ V) v z z :=
    ((path_potential_regular C.hk C.pars.1 (C.gain ht u j) C.hU C.hsc C.hlip C.x₀ C.hmode).2.1 v z).1
  have hA (i : Fin (C.w t u j).size) :
      Continuous (fun y : Y=>C.obs t u j x (keep y) i) :=
    (render_continuous C.frame (reads C.p C.H d) C.p1 _).comp (continuous_const.prodMk keep.continuous)
  have hR : Continuous (fun y : Y=>pathRead x w (C.obs t u j x) (keep y)) := by
    unfold pathRead
    exact continuous_const.add (continuous_finsetSum _ (fun i _=>(hA i).const_smul (w i)))
  have hB : Continuous (fun y : Y=>B (keep y)) :=
    (hessianRoot_continuous V hV hPSD).comp hR
  have hβ : β^2<1 := by
    change (Real.sqrt (p/(1+p)))^2<1
    rw [Real.sq_sqrt (by positivity : 0≤p/(1+p)),div_lt_iff₀ (by linarith)]
    linarith
  have hZ : Continuous (readMark C μ ζ s p) :=
    (z_C1 μ hβ).continuous.comp (normalizedRead β (full β (retained C.p C.H ζ s))).continuous
  have hc : Continuous (fun y : Y=>B (keep y) (readMark C μ ζ s p y)) := hB.clm_apply hZ
  have hEq : markRow C t u μ x ζ s p j=
      (fun y : Y=>ENNReal.ofReal (‖B (keep y) (readMark C μ ζ s p y)‖^2)) := by
    funext y
    dsimp only [markRow,row]
    congr 1
    have h := hessianRoot_inner V hV hPSD (pathRead x w (C.obs t u j x) (keep y))
      (readMark C μ ζ s p y) (readMark C μ ζ s p y)
    rw [hessianRoot_adjoint,real_inner_self_eq_norm_sq] at h
    exact h.symm
  rw [hEq]
  exact (hc.norm.pow 2).measurable.ennreal_ofReal

/-- The physical H* score-only bank is a nonnegative sub-bank of the
table's existing score-plus-all-curvature-column price. -/
theorem table_row (C : Data d) (t : ℝ) (u : C.ClockChoice)
    (μ : Measure X) (x : X) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (j : C.Idx)
    (y : ArraySpace (Total C.p C.H+1) d) :
    markRow C t u μ x ζ s p j y≤
      rowPrice μ (direction C.p C.H ζ) (amplitude (normFactor C.p C.H ζ) s) p
        C.U C.a (C.w t u j).d x (C.obs t u j x) y := by
  classical
  unfold rowPrice
  rw [physical_vector C.p1 ζ hs hp]
  exact Finset.single_le_sum (f:=fun k : Option N=>ENNReal.ofReal
    (row C t u x j y (column μ (gain p) (normalizedRead (gain p)
      (full (gain p) (retained C.p C.H ζ s)) y) k))) (fun _ _=>zero_le) (Finset.mem_univ none)

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let β := precisionGain p
    let e := full β (retained C.p C.H ζ s)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y,weighted t (fun j=>markRow C t u μ x ζ s p j y) ∂law)≤billRows C t u μ x ζ s p := by
  intro β e law
  rw [VisitCoefficientWeightedTable.integral _ _ _ (fun j=>measurable_row C ht u μ x ζ hp j)]
  apply VisitCoefficientWeightedTable.weighted_mono
  intro j
  exact lintegral_mono (table_row C t u μ x ζ hs hp j)

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff.measurable_row
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff.table_row
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff.actual
