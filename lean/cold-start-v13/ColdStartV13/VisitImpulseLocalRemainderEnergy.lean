import ColdStartV13.VisitImpulseNativeDeltaEnergy
import ColdStartV13.VisitCoefficientLocalZeroResidual
/-! Exact energies of the two original companions in the local skew
pairing: Rloc has no adjoint column, and Φ terminal Δ_C is a projection
of its own native physical velocity bill. -/
namespace ColdStartV13.VisitImpulseLocalRemainderEnergy
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientNativeChartData
open ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientLocalEndpoint ColdStartV13.VisitCoefficientInitialEndpoint
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalNativePrice
open ColdStartV13.VisitCoefficientTwoRows ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitImpulseNativeDeltaEnergy ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitCoefficientLocalBareDirection
open ColdStartV13.VisitCoefficientNativeTwoFields
open ColdStartV13.VisitCoefficientPhysicalChart ColdStartV13.VisitCoefficientLieDivergence
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ClockWeightedDivergence
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)

def raw (C:Data d) (u:C.ClockChoice) (x:E) (i:Root C.p) (a:Prefix C.p C.H)
    (y:ArraySpace (Total C.p C.H+1) d):E:=
  let l:=List.ofFn a.2
  let r:=radius C.q i.val l
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j:=nodeSlot C i a
  let W:=marksCLM d (VisitCoefficientQuietDirections.chart C.frame r x i.val l j y)
  localResidual C.frame hr.1 hr.2 (u i a) (center C.frame x i.val l y,WithLp.ofLp W)

theorem residual_eq (C:Data d) (u:C.ClockChoice) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (x:E) (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s p:ℝ):
    let μ:=Λ.condKernel x
    let β:=gain p
    let e:=full β (retained C.p C.H ζ s)
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y,ENNReal.ofReal (‖raw C u x i a y‖^2) ∂law)=
      energy C u i a true .residual Λ ζ 1 s x p:=by
  intro μ β e law
  have he:localRetained ζ (nodeSlot C i a) s 1=retained C.p C.H ζ s:=by
    funext k
    simp [localRetained]
  unfold energy energyAt
  dsimp only
  rw [he]
  apply lintegral_congr
  intro y
  have hb (k:Option Bool×Fin d):
      VisitCoefficientMaterialAdjoint.residual μ β e (nativeBare C u i a true .residual x k)
        (localN C u x i a true .residual k) y=
          includeBlock (some true) (raw C u x i a y) k:=by
    have hn:localN C u x i a true .residual k=(fun _=>0):=by
      funext v
      change rowMap (VisitCoefficientBlockExtraction.localP (nodeSlot C i a)) k 0=0
      exact map_zero _
    rw [hn,VisitCoefficientMaterialAdjoint.residual,rowAdjoint]
    simp [divergence,nativeBare,bareField,raw]
  change ENNReal.ofReal (‖raw C u x i a y‖^2)=
    ENNReal.ofReal (∑k,(VisitCoefficientMaterialAdjoint.residual μ β e (nativeBare C u i a true .residual x k)
      (localN C u x i a true .residual k) y)^2)
  simp_rw [hb]
  rw [←EuclideanSpace.real_norm_sq_eq,includeBlock_norm]

theorem deltaC_le (C:Data d) (u:C.ClockChoice) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (x:E) (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) {s p:ℝ} (hp:10≤p):
    let μ:=Λ.condKernel x
    let β:=gain p
    let e:=full β (retained C.p C.H ζ s)
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y,ENNReal.ofReal (‖portDelta C u μ x i a true ζ s p y false‖^2) ∂law)≤
      energy C u i a true .vel Λ ζ 1 s x p:=by
  intro μ β e law
  refine (lintegral_mono (g:=fun y=>ENNReal.ofReal (‖VisitImpulseNativeDeltaEnergy.delta C u μ x i a true ζ s p y‖^2)) ?_).trans
    (energy_eq C u Λ x i a true ζ (s:=s) hp).le
  intro y
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact WithLp.norm_fst_le E (p:=2) (VisitImpulseNativeDeltaEnergy.delta C u μ x i a true ζ s p y)

end
end ColdStartV13.VisitImpulseLocalRemainderEnergy
#print axioms ColdStartV13.VisitImpulseLocalRemainderEnergy.residual_eq
#print axioms ColdStartV13.VisitImpulseLocalRemainderEnergy.deltaC_le

