import ColdStartV13.VisitFreshPhysicalVelocity
import ColdStartV13.GainAxisInverseOperator
open private trajectories_gronwall from ColdStartV13.GainGlobal
open Set MeasureTheory ProbabilityTheory Real
open scoped NNReal ContDiff
namespace ColdStartV13.VisitFreshSkewBounds
open ColdStartV13.GainFirstBounds ColdStartV13.GainAxisInverseOperator ColdStartV13.VisitFreshPhysicalVelocity
open ColdStartV13.GainSkewScalar ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Uniform in the center and input. These explicit bounds concern the
very same witness passed to physical_orbit, not another trajectory. -/
theorem native {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (hs : 0<s) (hs1 : s<1) (S : E×E→ℝ→E)
    (hS : ∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (S p)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 t (S p t)) (Icc 0 s) t)
    (x : E) (φ : E≃E) (hφ : ∀ w,φ w=S (x,w) s) :
    let F := scaledPotential U a
    let μ := gibbs F
    let M := fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b=>S (b,w) s) x))
    let L : ℝ≥0 := ⟨exp (r*a*s), (exp_pos _).le⟩
    (∀ w, ‖M w‖≤exp (a*r^2*s)*(r*a*s)) ∧ LipschitzWith L φ ∧
      LipschitzWith (NNReal.mk a ha.le * L) (fun w=>axisForce μ F r x s (φ w)) := by
  intro F μ M L
  let A := fun t y (w : E)=> S (y,w) t
  have hX := v13_center_read_norm_bound hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 A
    (fun y w=>(hS (y,w)).1) (fun t ht y w=>(hS (y,w)).2 t ht) s (right_mem_Icc.mpr hs.le) x
  have hInv := actual_axis_inverse_operator hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x S hS φ hφ
  have hM (w : E) : ‖M w‖≤exp (a*r^2*s)*(r*a*s) := by
    rw [show ‖M w‖ = ‖(fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b=>S (b,w) s) x)‖ from norm_neg _]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hInv w) (hX w) (norm_nonneg _) (exp_pos _).le)
  let V := fun (t : ℝ) (w : E)=> -r • axisForce μ F r x t w
  let K : ℝ≥0 := ⟨r*a,mul_nonneg hr.le ha.le⟩
  have hV (t : ℝ) (ht : t∈Icc 0 s) : LipschitzWith K (V t) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have h := (axis_lip hk ha hr hr1 hU hsc hLip x₀ hmode ht.1 (ht.2.trans_lt hs1) x).norm_sub_le u v
    simp only [dist_eq_norm,V,←smul_sub,norm_smul,norm_neg,Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left h hr.le).trans_eq (by change r*(a*‖u-v‖)=(r*a)*‖u-v‖;ring)
  have hL : LipschitzWith L φ := by
    apply LipschitzWith.of_dist_le_mul
    intro w z
    have h := trajectories_gronwall hV ((hS (x,w)).2) ((hS (x,z)).2) s (right_mem_Icc.mpr hs.le)
    simp only [(hS (x,w)).1,(hS (x,z)).1,←hφ,sub_zero] at h
    exact h.trans_eq (mul_comm _ _)
  exact ⟨hM,hL,(axis_lip hk ha hr hr1 hU hsc hLip x₀ hmode hs.le hs1 x).comp hL⟩
#print axioms native
end
end ColdStartV13.VisitFreshSkewBounds
