import ColdStartV13.GainFlowJoint
import Mathlib.Analysis.ODE.Gronwall

/-!
# Quantitative second spatial variation of a compact-time flow

The Jacobians solve the checked first variation equation. Comparing
those equations for two initial values supplies a dimension-free
Lipschitz constant for the actual Jacobian. The second Fréchet bound
then follows without differentiating under any path integral.
-/

open Set Filter
open scoped Topology NNReal

open private trajectories_gronwall from ColdStartV13.GainGlobal

namespace ColdStartV13.GainHessianFlow

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

private local instance : NormedAddCommGroup (W→L[ℝ]W) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (W→L[ℝ]W) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (W→L[ℝ]W→L[ℝ]W) := ContinuousLinearMap.toNormedAddCommGroup

private theorem gronwall_zero_le {K M t : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) :
    gronwallBound 0 K M t ≤ M*t*Real.exp (K*t) := by
  by_cases h : K = 0
  · rw [h,gronwallBound_K0]
    simp
  have hK' : 0 < K := lt_of_le_of_ne hK (Ne.symm h)
  have hp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K*t)))
    (Real.exp_nonneg (K*t))
  have hE : Real.exp (-(K*t))*Real.exp (K*t) = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  rw [add_mul,hE,one_mul] at hp
  have h := mul_le_mul_of_nonneg_left (show Real.exp (K*t)-1 ≤ (K*t)*Real.exp (K*t) by linarith)
    (div_nonneg hM hK)
  simp only [gronwallBound_of_K_ne_0 hK'.ne',zero_mul,zero_add]
  refine h.trans_eq ?_
  field_simp

set_option maxHeartbeats 600000 in
/-- Quantitative compact-time ODE Hessian: if the spatial velocity and
its spatial Jacobian have uniform Lipschitz constants K and L then
the actual Hessian norm at time t is at most
`L (t−a) exp(3K(t−a))`. -/
theorem flow_hessian_norm {a b : ℝ} (hab : a < b)
    (f : ℝ→W→W) (K L : ℝ≥0)
    (hK : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hfc : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (D : ℝ×W→W→L[ℝ]W)
    (hD : ∀ t ∈ Icc a b, ∀ z, HasFDerivAt (f t) (D (t,z)) z)
    (hDc : ∀ t ∈ Icc a b, ∀ z, ContinuousAt D (t,z))
    (hDL : ∀ t ∈ Icc a b, LipschitzWith L (fun z => D (t,z)))
    (α : W→ℝ→W) (hα₀ : ∀ x, α x a = x)
    (hα : ∀ x t, t ∈ Icc a b → HasDerivWithinAt (α x) (f t (α x t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, ∀ x,
      ‖fderiv ℝ (fderiv ℝ (fun y => α y t)) x‖ ≤ (L:ℝ)*(t-a)*Real.exp (3*(K:ℝ)*(t-a)) := by
  intro t ht x
  obtain ⟨J,hJ₀,hJ,_,hJx,_⟩ := ColdStartV13.GainFlowJoint.flow_joint_contDiffOn hab
    f K hK hfc D hD hDc α hα₀ hα
  have hαL (u : ℝ) (hu : u ∈ Icc a b) (p q : W) :
      dist (α p u) (α q u) ≤ Real.exp ((K:ℝ)*(u-a))*dist p q := by
    have hv := trajectories_gronwall hK (hα p) (hα q) u hu
    rw [hα₀,hα₀,mul_comm] at hv
    exact hv
  have hDnorm (u : ℝ) (hu : u ∈ Icc a b) (p : W) : ‖D (u,p)‖ ≤ (K:ℝ) := by
    rw [← (hD u hu p).fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ (hK u hu)
  have hJn (p : W) (u : ℝ) (hu : u ∈ Icc a b) :
      ‖J p u‖ ≤ Real.exp ((K:ℝ)*(u-a)) := by
    rw [← (hJx u hu p).fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ
      (LipschitzWith.of_dist_le_mul (K:=⟨_,Real.exp_nonneg _⟩) (hαL u hu))
  have hLJ : LipschitzWith
      ⟨(L:ℝ)*(t-a)*Real.exp (3*(K:ℝ)*(t-a)),mul_nonneg (mul_nonneg L.coe_nonneg (sub_nonneg.mpr ht.1)) (Real.exp_nonneg _)⟩ (fun p => J p t) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    let E₁ := Real.exp ((K:ℝ)*(t-a))
    let M := (L:ℝ)*E₁^2*dist p q
    have hE₁ : 0 ≤ E₁ := Real.exp_nonneg _
    have hM : 0 ≤ M := by dsimp [M]; positivity
    let C := fun u => J p u-J q u
    let Cp := fun u => (D (u,α p u)).comp (J p u)-(D (u,α q u)).comp (J q u)
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hCd (u : ℝ) (hu : u ∈ Icc a t) : HasDerivWithinAt C (Cp u) (Icc a t) u :=
      ((hJ p u (hsub hu)).sub (hJ q u (hsub hu))).mono hsub
    have hC (u : ℝ) (hu : u ∈ Ico a t) : ‖Cp u‖ ≤ (K:ℝ)*‖C u‖+M := by
      have hu' : u ∈ Icc a b := hsub (Ico_subset_Icc_self hu)
      let P := D (u,α p u)
      let Q := D (u,α q u)
      have hEq : Cp u = P.comp (C u)+(P-Q).comp (J q u) := by
        change P.comp (J p u)-Q.comp (J q u) =
          P.comp (J p u-J q u)+(P-Q).comp (J q u)
        rw [ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp]
        abel
      have he : Real.exp ((K:ℝ)*(u-a)) ≤ E₁ :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2.le _) K.coe_nonneg)
      have hJQ : ‖J q u‖ ≤ E₁ := (hJn q u hu').trans he
      have hDx : ‖P-Q‖ ≤ (L:ℝ)*E₁*dist p q := by
        have hX := (hDL u hu').dist_le_mul (α p u) (α q u)
        rw [dist_eq_norm] at hX
        have hy := (hαL u hu' p q).trans (mul_le_mul_of_nonneg_right he dist_nonneg)
        exact hX.trans ((mul_le_mul_of_nonneg_left hy L.coe_nonneg).trans_eq (by ring))
      have hPC : ‖P.comp (C u)‖ ≤ (K:ℝ)*‖C u‖ :=
        (P.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right (hDnorm u hu' (α p u)) (norm_nonneg _))
      have hPE : ‖(P-Q).comp (J q u)‖ ≤ M :=
        ((P-Q).opNorm_comp_le _).trans
          ((mul_le_mul hDx hJQ (norm_nonneg _) (by positivity)).trans_eq (by dsimp [M]; ring))
      rw [hEq]
      exact (norm_add_le _ _).trans (add_le_add hPC hPE)
    have hC₀ : C a = 0 := by simp [C,hJ₀]
    have hCt := norm_le_gronwallBound_of_norm_deriv_right_le
      (fun u hu => (hCd u hu).continuousWithinAt)
      (fun u hu => (hCd u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu))
      (show ‖C a‖ ≤ 0 by rw [hC₀,norm_zero]) hC t (right_mem_Icc.mpr ht.1)
    have hG := hCt.trans (gronwall_zero_le K.coe_nonneg hM)
    rw [dist_eq_norm]
    change ‖C t‖ ≤ (L:ℝ)*(t-a)*Real.exp (3*(K:ℝ)*(t-a))*dist p q
    refine hG.trans_eq ?_
    dsimp [M,E₁]
    rw [show 3*(K:ℝ)*(t-a) = (K:ℝ)*(t-a)+((K:ℝ)*(t-a)+(K:ℝ)*(t-a)) by ring,
      Real.exp_add,Real.exp_add]
    ring
  rw [show fderiv ℝ (fun y => α y t) = fun y => J y t from funext (fun y => (hJx t ht y).fderiv)]
  exact norm_fderiv_le_of_lipschitz ℝ hLJ

end
end ColdStartV13.GainHessianFlow
