import ColdStartV13.VisitGaussianPostfitLocalStencils
import ColdStartV13.VisitGaussianPostfitThetaDamping

namespace ColdStartV13.VisitGaussianActualPostfitLocal
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGrid ColdStartV13.QuadratureTensor ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead
open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.ComparisonTableTree ColdStartV13.VisitCoefficients
open ColdStartV13.V13GainPhysicalRows ColdStartV13.ImplicitRowVolterra
open ColdStartV13.V13GainPhysicalSolution ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularSource ColdStartV13.VisitGaussianOrderedCubeTable
open ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitShift ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.VisitCoefficientLocalCPrecision ColdStartV13.VisitCoefficientActualEightPortWiring
open ColdStartV13.VisitCoefficientNativeValueRows ColdStartV13.VisitCoefficientNativePortEnd
open ColdStartV13.VisitCoefficientInteriorNodeCancel ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitGaussianPostfitThetaReader ColdStartV13.VisitGaussianPostfitThetaDamping
open ColdStartV13.LocalZeroGainBlock ColdStartV13.VisitGaussianLocalMismatch
open ColdStartV13.VisitGaussianInitialMismatch (rms)
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path" => C(UnitInterval,E)
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

def clockError (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (φ:E≃E) (Ψ:ℝ→Z→Z)
    (u:ℝ) (dot b term:Bool) (z:Z):E:=
  VisitCoefficientAllClockRows.native C.frame hr hr1 x u dot b term z-
    observe φ Ψ (velocity C x hr hr1) u dot b term z

def thetaError (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E)
    (A:ℝ→ℝ→E→E→E) (Ψ:ℝ→Z→Z) (u v c:ℝ) (vert:Bool) (z:Z):E:=
  let y:=Ψ u z
  if vert then fitG C.frame hr hr1 x u c z-A (tilt (C.q^2) C.L c) 0 x y.2
  else fitW C.frame hr hr1 x u v c z-
    orderedRead A r x y.1 y.2 (time C.p (C.q^2) v) (tilt (C.q^2) C.L c)

set_option maxHeartbeats 600000 in
/-- All native output paths, first derivatives, and the literal two
observation coordinates on the very table furnishing local nodal accuracy. -/
theorem on_table (C:Data d) (i:Root C.p) (l:Prefix C.p C.H) (B:ℕ)
    (hA₀:8040≤C.A) (hAB:2*(2*(B+8)+3)+1≤C.A):
    let r:=radius C.q i.val (List.ofFn l.2)
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn l.2)
    let e:=(base C)⁻¹^B
    ∀ (A:ℝ→ℝ→E→E→E) (φ:E→E≃E) (Ψ:E→ℝ→Z→Z),SmoothGenuine C r A φ Ψ →
    ∀(x:E)(Y Q:Cube C.p→X→Path),
      (∀j y,Y j y=affine r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) y+
        orderedOp r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) (Q j y)) →
      (∀j y u,Q j y u=posteriorForce (scaledPotential C.U C.a)
        (width r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) u) (Y j y u)) →
      ∀u∈unit,
        (∀dot b term:Bool,let H:=clockError C hr.1 hr.2 x (φ x) (Ψ x) u dot b term
           MemLp H 2 Γ ∧ rms Γ H≤e+(e+e)/3) ∧
        (∀v∈unit,∀c∈unit,∀b:Bool,let H:=thetaError C hr.1 hr.2 x A (Ψ x) u v c b
           MemLp H 2 Γ ∧ rms Γ H≤e+(e+e)/3):=by
  intro r hr e A φ Ψ HG x Y Q hY hQ u hu
  have HN:=VisitGaussianPostfitLocalStencils.actual C i l B hA₀ hAB A φ Ψ HG x
  have he:0≤e:=pow_nonneg (inv_nonneg.mpr (show 0≤base C by unfold base;positivity)) _
  have hP:∀t∈unit,MeasurePreserving (Ψ x t) Γ Γ:=fun t ht=>((HG.1.2.2.2 x).2 t ht).1
  have W(j:Cube C.p):=
    (HN (node ((2^C.p)^2) j.1) (node_mem_unitInterval _ _)).1
     (node (2^C.p) j.2.1) (node_mem_unitInterval _ _) (node (2^C.p) j.2.2) (node_mem_unitInterval _ _)
  have Gs(j:Cube C.p):MemLp (gerr C r x (Ψ x) A j) 2 Γ ∧ rms Γ (gerr C r x (Ψ x) A j)≤e:=by
    rw [gerr_eq]
    exact (HN (node ((2^C.p)^2) j.1) (node_mem_unitInterval _ _)).2.1
      (node (2^C.p) j.2.2) (node_mem_unitInterval _ _)
  constructor
  · intro dot b term H
    have R:=(HN u hu).2.2 dot b term
    exact VisitCoefficientAllPortFeedback.actual C hr.1 hr.2 x Y Q hY hQ (Ψ x) A HG.1.1 HG.1.2.1
      hP e e he he u hu dot b term (observe (φ x) (Ψ x) (velocity C x hr.1 hr.2) u dot b term)
      e W Gs R.1 R.2
  · intro v hv c hc vert H
    let eF:=C.a*((e+e)/(1-C.a*ColdStartV13.ComparisonTableBounds.rowBound C.p C.q))
    have HF:=VisitCoefficientGaussianNodeTransfer.solved_from_two C hr.1 hr.2 x Y Q hY hQ
      (Ψ x) A HG.1.1 HG.1.2.1 hP e e he he W Gs
    have eQ(j:Cube C.p):table Q r x (Ψ x) j=sample C r x (Ψ x) A j:=
      funext (fun z=>(grid C hr.1 hr.2 x Y Q hY hQ (Ψ x) A HG.1.1 HG.1.2.1 j z).1)
    have HM(j:Cube C.p):
        let D:=fun z=>actualForce C.frame hr.1 hr.2 (x,z) j-sample C r x (Ψ x) A j z
        MemLp D 2 Γ ∧ rms Γ D≤eF:=by
      intro D
      obtain ⟨hl,hb,_⟩:=frame_price C
      dsimp only [D]
      rw [←eQ j]
      simpa only [eF,hl,hb] using HF j
    have R:=reads C hr.1 hr.2 x A (Ψ x) u v c e e eF
      ((HN u hu).1 v hv c hc) ((HN u hu).2.1 c hc) HM
    cases vert
    · exact ⟨R.1.1,R.1.2.trans (add_le_add le_rfl
        (damp C _ _ (wrow C hr.1 hr.2 hu hv hc) (add_nonneg he he)))⟩
    · exact ⟨R.2.1,R.2.2.trans (add_le_add le_rfl
        (damp C _ _ (grow C hr.1 hr.2 hu hc) (add_nonneg he he)))⟩
end
end ColdStartV13.VisitGaussianActualPostfitLocal

#print axioms ColdStartV13.VisitGaussianActualPostfitLocal.on_table
