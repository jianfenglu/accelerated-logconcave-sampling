import ColdStartV13.VisitMovingGainScore
import ColdStartV13.VisitActualPositionSourceLaw
import ColdStartV13.VisitObservedPhaseDensityEnvelope
namespace ColdStartV13.VisitFixedGainContinuity
open MeasureTheory ProbabilityTheory InnerProductSpace WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply ColdStartV13.VisitJointPhaseWhite
open scoped RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem lift_cross_zero {n d : ℕ} (q v : Fin n→ℝ) (h : ∑ j, q j * v j = 0) :
    (lift (d:=d) q).adjoint.comp (lift v) = 0 := by
  ext z i
  rw [ContinuousLinearMap.comp_apply,adjoint_apply_coord]
  simp only [lift_apply,zero_apply,PiLp.zero_apply]
  calc
    _ = ∑ j, (q j*v j)*z i := Finset.sum_congr rfl (fun j _ => by ring)
    _ = 0 := by rw [← Finset.sum_mul,h,zero_mul]

theorem unit_tangent {n : ℕ} (c : ℝ→Fin n→ℝ) (v : Fin n→ℝ) (t : ℝ)
    (hv : ∀ i, HasDerivAt (fun s => c s i) (v i) t)
    (hc : (fun s => ∑ i,(c s i)^2) =ᶠ[𝓝 t] (fun _ => 1)) : ∑ i,c t i*v i = 0 := by
  have hd : HasDerivAt (fun s => ∑ i,(c s i)^2) (∑ i,2*(c t i*v i)) t := by
    convert (HasDerivAt.sum (u:=Finset.univ) (fun i _ => (hv i).mul (hv i))) using 1
    · funext s; simp only [Finset.sum_apply,pow_two,Pi.mul_apply]
    · apply Finset.sum_congr rfl; intro i _; ring
  have hh := (hc.hasDerivAt_iff.1 hd).unique (hasDerivAt_const t (1:ℝ))
  rw [← Finset.mul_sum] at hh
  linarith

/-- At fixed X set j to the log retained likelihood and b=dot q times
its observed velocity score. This is the manuscript's chosen gain
velocity, not an ambient rotation. Both divergence and the derivative
of the relative density along b vanish because q* dot q = 0. -/
theorem gain_pde_at {n d : ℕ} (j : Space d→ℝ) (hj : ContDiff ℝ 2 j)
    (c : ℝ→Fin n→ℝ) (v : Fin n→ℝ) (t : ℝ)
    (hv : ∀ i, HasDerivAt (fun s => c s i) (v i) t)
    (hT : ∑ i, c t i*v i = 0) (A : ArraySpace n d) :
    let Q := lift (d:=d) (c t)
    let W := lift (d:=d) v
    let H := fun Z => j (Q.adjoint Z)
    let b := fun Z => W (gradient j (Q.adjoint Z))
    let div := LinearMap.trace ℝ (ArraySpace n d) (fderiv ℝ b A).toLinearMap
    div = 0 ∧ fderiv ℝ H A (b A) = 0 ∧
    HasDerivAt (fun s => j ((lift (c s)).adjoint A))
      (-div - (fderiv ℝ H A (b A) - ⟪A,b A⟫_ℝ)) t := by
  intro Q W H b div
  have horth : Q.adjoint.comp W = 0 := lift_cross_zero (c t) v hT
  have hzero (z : Space d) : Q.adjoint (W z) = 0 := DFunLike.congr_fun horth z
  have hg : ContDiff ℝ 1 (gradient j) := by
    change ContDiff ℝ 1 ((toDual ℝ (Space d)).symm ∘ fderiv ℝ j)
    exact (toDual ℝ (Space d)).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp (hj.fderiv_right (by norm_num))
  let J := fderiv ℝ (gradient j) (Q.adjoint A)
  have hF : HasFDerivAt b (W.comp (J.comp Q.adjoint)) A :=
    W.hasFDerivAt.comp A ((hg.differentiable (by norm_num) _).hasFDerivAt.comp A Q.adjoint.hasFDerivAt)
  have hDiv : div = 0 := by
    unfold div
    rw [hF.fderiv]
    change LinearMap.trace ℝ (ArraySpace n d) (W.toLinearMap.comp (J.comp Q.adjoint).toLinearMap) = _
    rw [LinearMap.trace_comp_comm']
    have hz : (J.comp Q.adjoint).toLinearMap.comp W.toLinearMap = 0 := by
      apply LinearMap.ext; intro x; change J (Q.adjoint (W x)) = 0; rw [hzero,map_zero]
    rw [hz,map_zero]
  have ha := (hj.differentiable (by norm_num) (Q.adjoint A)).hasFDerivAt
  have hH : fderiv ℝ H A (b A) = 0 := by
    change fderiv ℝ (j ∘ Q.adjoint) A (W _) = 0
    rw [(ha.comp A Q.adjoint.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,hzero,map_zero]
  refine ⟨hDiv,hH,?_⟩
  have h := ha.comp_hasDerivAt t (VisitMovingGainScore.adjoint_velocity c v t hv A)
  change HasDerivAt (j ∘ fun s => (lift (c s)).adjoint A) _ t
  rw [hDiv,hH,neg_zero,zero_sub,neg_sub,sub_zero]
  have he : ⟪A,b A⟫_ℝ = (fderiv ℝ j (Q.adjoint A)) (W.adjoint A) := by
    rw [← inner_gradient_left, W.adjoint_inner_right]
    exact real_inner_comm _ _
  rw [he]
  exact h
end
end ColdStartV13.VisitFixedGainContinuity
#print axioms ColdStartV13.VisitFixedGainContinuity.gain_pde_at