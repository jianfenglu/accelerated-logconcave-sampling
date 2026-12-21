import ColdStartV13.VisitImpulseLocalResidualRegularity
import ColdStartV13.VisitImpulseLocalSkewTest

/-! Finiteness of the literal nonzero-score phase fields on the actual
native tape. All bounds here are qualitative; quantitative L² bills
are retained separately in the native Hessian and endpoint theorems. -/
namespace ColdStartV13.VisitImpulseLocalRawFieldBaseL2
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientPhysicalChart
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitImpulseFullArrayPair ColdStartV13.VisitImpulseLocalSkewTest
open ColdStartV13.VisitImpulseLocalResidualRegularity ColdStartV13.LocalResidualNodes
open scoped ENNReal NNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

theorem center_lip (C:Data d) (x:E) (i:Clock C.p) (l:List (Clock C.p)) :
    ∃L:ℝ≥0,LipschitzWith L (center (H:=C.H) C.frame x i l) := by
  let R:=reads C.p C.H d
  exact C.frame.physicalCenter_lipschitz
    (show LipschitzWith 0 (fun _:Tape C=>x) from LipschitzWith.const _)
    (R.Z.lipschitzWith.comp keep.lipschitzWith)
    (fun k=>⟨_,(R.W k).lipschitzWith.comp keep.lipschitzWith⟩)
    (fun k=>⟨_,(R.G k).lipschitzWith.comp keep.lipschitzWith⟩) i l

theorem lip_memLp {A B:Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology B] {ρ:Measure A} [IsFiniteMeasure ρ]
    (f:A→B) {K:ℝ≥0} (hf:LipschitzWith K f) (hρ:MemLp (id:A→A) 2 ρ) :
    MemLp f 2 ρ := by
  let M:=fun y:A=>‖f 0‖+(K:ℝ)*‖y‖
  have hConst:MemLp (fun _ : A=>‖f 0‖) 2 ρ:=memLp_const ‖f 0‖
  have hNorm:MemLp (fun y:A=>‖y‖) 2 ρ:=hρ.norm
  have hScaled:MemLp (fun y:A=>(K:ℝ)*‖y‖) 2 ρ:=hNorm.const_smul (K:ℝ)
  have hM:MemLp M 2 ρ:=hConst.add hScaled
  refine hM.mono hf.continuous.aestronglyMeasurable (ae_of_all _ fun y=>?_ )
  rw [show ‖M y‖=M y from Real.norm_of_nonneg (by unfold M; positivity)]
  calc
    ‖f y‖=‖(f y-f 0)+f 0‖:=by rw [sub_add_cancel]
    _≤‖f y-f 0‖+‖f 0‖:=norm_add_le _ _
    _≤(K:ℝ)*‖y‖+‖f 0‖:=by
      apply add_le_add _ le_rfl
      simpa only [sub_zero] using hf.norm_sub_le y (0:A)
    _=M y:=add_comm _ _

theorem residual (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (t:ℝ) (x:E)
    (i:Clock C.p) (l:List (Clock C.p)) (j:Fin (size C.p C.H))
    (ρ:Measure (Tape C)) [IsFiniteMeasure ρ] (hρ:MemLp (id:Tape C→Tape C) 2 ρ) :
    MemLp (fun y=>localResidual C.frame hr hr1 t (center C.frame x i l y,
      VisitImpulseFullArrayPair.pair j y)) 2 ρ := by
  obtain ⟨_,hC⟩:=center_lip C x i l
  obtain ⟨_,hR⟩:=lipschitz C hr hr1 t
  let J:Tape C→L[ℝ]Z:=pairLin j
  exact lip_memLp _ (hR.comp (hC.prodMk J.lipschitzWith)) hρ

/-- An actual source field of controlled linear growth is square integrable. -/
theorem linear_growth_memLp {A B W:Type*} [MeasurableSpace A] [NormedAddCommGroup B]
    [NormedAddCommGroup W] {ρ:Measure A} [IsFiniteMeasure ρ]
    {F:A→B} {w:A→W} (hF:AEStronglyMeasurable F ρ) (hW:MemLp w 2 ρ)
    {P:ℝ} (hP:0≤P) (hGrow:∀y,‖F y‖≤P*(1+‖w y‖)) :
    MemLp F 2 ρ :=by
  have hOne:MemLp (fun _ : A=>(1:ℝ)) 2 ρ:=memLp_const (1:ℝ)
  have hSum:MemLp (fun y=>1+‖w y‖) 2 ρ:=hOne.add hW.norm
  have hN:MemLp (fun y=>P*(1+‖w y‖)) 2 ρ:=hSum.const_smul P
  refine hN.mono hF (ae_of_all _ fun y=>?_ )
  rw [Real.norm_of_nonneg (mul_nonneg hP (by positivity))]
  exact hGrow y

end
end ColdStartV13.VisitImpulseLocalRawFieldBaseL2
#print axioms ColdStartV13.VisitImpulseLocalRawFieldBaseL2.center_lip
#print axioms ColdStartV13.VisitImpulseLocalRawFieldBaseL2.residual
#print axioms ColdStartV13.VisitImpulseLocalRawFieldBaseL2.linear_growth_memLp
