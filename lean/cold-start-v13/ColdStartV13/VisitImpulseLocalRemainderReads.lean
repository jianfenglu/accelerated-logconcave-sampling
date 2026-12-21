import ColdStartV13.VisitImpulseLocalRemainderEnergy
import ColdStartV13.VisitImpulseLocalNativeSkewCancellation

/-! Exact physical pair readbacks on the original θ=1 native tape.
The coefficient-one correction affects W, not G. These are algebraic
identities and do not assume or introduce a Gaussian G. -/
namespace ColdStartV13.VisitImpulseLocalRemainderReads
open MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientLocalBareDirection ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientLocalZeroFibre ColdStartV13.VisitCoefficientLocalZeroResidual
open ColdStartV13.VisitImpulseLocalLeadingClock ColdStartV13.VisitCoefficientLocalZeroVelocity
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitImpulseNativeDeltaEnergy ColdStartV13.VisitFreshFittedClock
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E
local notation "Y"=>VisitImpulseLocalSkewTest.Tape

theorem marks (C:Data d) (x:E) (i:Root C.p) (a:Prefix C.p C.H) (y:Y C):
    let l:=List.ofFn a.2
    let r:=radius C.q i.val l
    let j:=nodeSlot C i a
    let w:=VisitImpulseFullArrayPair.pair (d:=d) j y
    WithLp.ofLp (marksCLM d (chart C.frame r x i.val l j y))=w :=by
  intro l r j w
  let xₐ:=center C.frame x i.val l y
  have hT:chart C.frame r x i.val l j y=Y0 r xₐ w.1 w.2:=by
    change includeBlock none (r⁻¹ • xₐ)+localP j y=_
    simp only [localP,add_apply,ContinuousLinearMap.comp_apply,w,VisitImpulseFullArrayPair.pair,slots,Y0]
  rw [hT,refresh_marks]

theorem port (C:Data d) (u:C.ClockChoice) (μ:Measure E) (x:E)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s p:ℝ) (y:Y C) (b:Bool):
    let l:=List.ofFn a.2
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j:=nodeSlot C i a
    let β:=gain p
    let e:=full β (retained C.p C.H ζ s)
    let xₐ:=center C.frame x i.val l y
    let w:=VisitImpulseFullArrayPair.pair (d:=d) j y
    let Zβ:=(s*reduced C.p C.H ζ j) • z μ β (normalizedRead β e y)
    let V:=velocity C xₐ hr.1 hr.2 w-skewScore C hr.1 hr.2 xₐ w Zβ
    portDelta C u μ x i a true ζ s p y b=
      VisitImpulseLocalLeadingClock.delta C hr.1 hr.2 xₐ b (u i a) w V:=by
  intro l hr j β e xₐ w Zβ V
  unfold portDelta ColdStartV13.VisitCoefficientLocalZeroVelocity.Δ
  dsimp only
  change (dotRow C hr.1 hr.2 xₐ b (u i a) w-
    fderiv ℝ (clockRow C hr.1 hr.2 xₐ b (u i a)) w (velocity C xₐ hr.1 hr.2 w))+
    fderiv ℝ (clockRow C hr.1 hr.2 xₐ b (u i a)) w (skewScore C hr.1 hr.2 xₐ w Zβ)=_
  rw [VisitImpulseLocalLeadingClock.delta,show V=velocity C xₐ hr.1 hr.2 w-
    skewScore C hr.1 hr.2 xₐ w Zβ from rfl,map_sub]
  abel

end
end ColdStartV13.VisitImpulseLocalRemainderReads
#print axioms ColdStartV13.VisitImpulseLocalRemainderReads.marks
#print axioms ColdStartV13.VisitImpulseLocalRemainderReads.port
