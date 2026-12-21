import ColdStartV13.VisitActualChartGainPDE
import ColdStartV13.VisitTwoDensityMaterial
namespace ColdStartV13.VisitGainDivergenceCancellation
open Set MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitChartDivergence ColdStartV13.VisitChartContinuity ColdStartV13.VisitAmbientGainPDE
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitFixedGainContinuity
noncomputable section
set_option maxHeartbeats 650000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem logdet_C2 (C : E≃E) (hC : ContDiff ℝ 3 C) (hi : Differentiable ℝ C.symm) :
    ContDiff ℝ 2 (logdet C) := by
  have hJ := ColdStartV13.VisitFullArrayChart.determinant_C2.comp (hC.fderiv_right (m:=2) (by norm_num))
  have hL := hJ.log (fun x => (det_inverse (hC.differentiable (by norm_num)) hi x).1)
  rw [show logdet C = (fun x => Real.log ((fderiv ℝ C x).det)) from funext (fun _ => Real.log_abs _)]
  exact hL

theorem pushed_zero_div (C : E≃E) (hC : ContDiff ℝ 3 C) (hi : ContDiff ℝ 3 C.symm)
    (b : E→E) (hb : Differentiable ℝ b) (hn : ∀ z,div b z=0) :
    Differentiable ℝ (push C b) ∧ Differentiable ℝ (div (push C b)) := by
  have hfd := (hC.fderiv_right (m:=2) (by norm_num)).differentiable (by norm_num)
  have hid := hi.differentiable (by norm_num)
  have hP : Differentiable ℝ (push C b) := (hfd.clm_apply hb).comp hid
  have hJ := ((logdet_C2 C hC hid).fderiv_right (m:=1) (by norm_num)).differentiable_one
  have e : div (push C b) = (fun z => fderiv ℝ (logdet C) z (b z)) ∘ C.symm := by
    funext y
    have h := div_push C (hC.of_le (by norm_num)) hid b hb (C.symm y)
    rw [Equiv.apply_symm_apply,hn,zero_add] at h
    exact h
  exact ⟨hP,e ▸ (hJ.clm_apply hb).comp hid⟩

theorem full_zero {d n : ℕ} (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hp : ∀ z,0<k z)
    (c : ℝ→Fin n→ℝ) (v : Fin n→ℝ) (t : ℝ) (hv : ∀ i,HasDerivAt (fun s=>c s i) (v i) t)
    (ht : ∑ i,c t i*v i=0) (z : State d n) : div (full k (c t) v) z = 0 := by
  obtain ⟨x,A⟩ := z
  let j := fun y : Space d => mid k (x,y)
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm
  have hj : ContDiff ℝ 2 j := (hk.log (fun z => (hp z).ne')).comp
    (T.contDiff.comp (contDiff_const.prodMk contDiff_id))
  have hf := full_div (vector k (c t) v) (vector_diff k hk hp (c t) v) x A
  exact hf.trans (gain_pde_at j hj c v t hv ht A).1

theorem gain_div_diff {d n : ℕ} (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hp : ∀ z,0<k z)
    (c : ℝ→Fin n→ℝ) (v : Fin n→ℝ) (t : ℝ) (hv : ∀ i,HasDerivAt (fun s=>c s i) (v i) t)
    (ht : ∑ i,c t i*v i=0) (C : State d n ≃ State d n) (hC : ContDiff ℝ 3 C) (hi : ContDiff ℝ 3 C.symm) :
    let b := push C (full k (c t) v)
    Differentiable ℝ b ∧ Differentiable ℝ (div b) :=
  pushed_zero_div C hC hi _ ((differentiable_const _).prodMk (vector_diff k hk hp (c t) v))
    (full_zero k hk hp c v t hv ht)

end
end ColdStartV13.VisitGainDivergenceCancellation
#print axioms ColdStartV13.VisitGainDivergenceCancellation.gain_div_diff
