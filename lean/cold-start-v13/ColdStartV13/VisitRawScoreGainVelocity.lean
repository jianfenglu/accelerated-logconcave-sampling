import ColdStartV13.VisitPricedObservedScore
import ColdStartV13.VisitRawLogPrice
namespace ColdStartV13.VisitRawScoreGainVelocity
open InnerProductSpace WithLp
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitAmbientGainPDE ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitPricedObservedScore
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 650000

/-- The physical read score generating the true gain velocity is a fixed
linear observation of the raw ABSOLUTE log score plus the Gaussian read.
No ratio bound on a hypothetical different k is required. -/
theorem column_score {d n : ℕ} (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hp : ∀ x,0<k x)
    (c : Fin n→ℝ) (hc : (lift (d:=d) c).adjoint.comp (lift c) = ContinuousLinearMap.id ℝ (Space d)) (x : Space d) (A : ArraySpace n d) :
    let Q := lift (d:=d) c
    let j := fun y => mid k (x,y)
    let U := (ContinuousLinearMap.inr ℝ (Space d) (ArraySpace n d)).comp Q
    gradient j (Q.adjoint A) = Q.adjoint A +
      (toDual ℝ (Space d)).symm ((fderiv ℝ (Real.log ∘ raw k c) (x,A)).comp U) := by
  intro Q j U
  have hQ := hc
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm
  have hj : ContDiff ℝ 2 j := (hk.log (fun z=>(hp z).ne')).comp (T.contDiff.comp (contDiff_const.prodMk contDiff_id))
  have hF := ((hj.differentiable (by norm_num) (Q.adjoint A)).hasFDerivAt.comp A Q.adjoint.hasFDerivAt).fderiv
  apply (toDual ℝ (Space d)).injective
  rw [map_add,LinearIsometryEquiv.apply_symm_apply]
  rw [gradient,LinearIsometryEquiv.apply_symm_apply]
  ext v
  change fderiv ℝ j (Q.adjoint A) v =
    ⟪Q.adjoint A,v⟫_ℝ + fderiv ℝ (Real.log ∘ raw k c) (x,A) (0,Q v)
  rw [input_spatial k hk hp c x A (Q v)]
  change _ = _ + (fderiv ℝ (j ∘ Q.adjoint) A (Q v) - _)
  rw [hF,ContinuousLinearMap.comp_apply,show Q.adjoint (Q v) = v from DFunLike.congr_fun hQ v,
    Q.adjoint_inner_left]
  ring

theorem raw_vel_jet {d n : ℕ} (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hp : ∀ x,0<k x)
    (c v : Fin n→ℝ) (hc : (lift (d:=d) c).adjoint.comp (lift c) = ContinuousLinearMap.id ℝ (Space d)) (hL : Jet (fderiv ℝ (Real.log ∘ raw k c))) :
    Jet (full k c v) := by
  let X := Space d
  let A := ArraySpace n d
  let S := State d n
  let Q := lift (d:=d) c
  let U := (ContinuousLinearMap.inr ℝ X A).comp Q
  let Z := (ContinuousLinearMap.compL ℝ X S ℝ).flip U
  let R := (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let H := (ContinuousLinearMap.inr ℝ X A).comp (lift (d:=d) v)
  have hA := jet_linear (Q.adjoint.comp (ContinuousLinearMap.snd ℝ X A))
  have hS := Jet.linear_after R (Jet.linear_after Z hL)
  have h := Jet.linear_after H (jet_add hA hS)
  have he : full k c v = H ∘ (fun z : S => Q.adjoint z.2+R (Z (fderiv ℝ (Real.log ∘ raw k c) z))) := by
    funext z
    obtain ⟨x,A⟩ := z
    change ((0 : X),(lift v) (gradient (fun y => mid k (x,y)) (Q.adjoint A))) = _
    rw [column_score k hk hp c hc x A]
    rfl
  rw [he]; exact h
end
end ColdStartV13.VisitRawScoreGainVelocity
#print axioms ColdStartV13.VisitRawScoreGainVelocity.raw_vel_jet
