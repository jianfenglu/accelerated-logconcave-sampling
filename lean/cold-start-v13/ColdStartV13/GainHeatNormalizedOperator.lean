import ColdStartV13.GainMixedConditional
import ColdStartV13.GainSpatialHS
import ColdStartV13.GainHeatForce

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology NNReal
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.GainHeatForce ColdStartV13.GainHeatHessian
open ColdStartV13.GainActualForwardClock ColdStartV13.ForceMixing
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.RelativeDeBruijn

namespace ColdStartV13.GainHeatNormalizedOperator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private local instance : NormedAddCommGroup (V ι→L[ℝ]V ι) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (V ι→L[ℝ]V ι) := ContinuousLinearMap.toNormedSpace

omit [DecidableEq ι] in
/-- Express the true derivative of the center Jacobian at positive radius
in the exact paired scalar convention of the heat transport theorem. -/
theorem centerJacobian_test_derivative {U : V ι→ℝ} {κ a ρ : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hρ : 0 < ρ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (y w v : V ι) (dr : ℝ) (dy : V ι) :
    let F := scaledPotential U a
    let μ := gibbs F
    let f := meanForce μ F
    let J := fun p : ℝ × V ι => fderiv ℝ (f p.1) p.2
    inner ℝ w ((fderiv ℝ J (ρ,y) (dr,dy)) v) =
      dr * deriv (fun b => inner ℝ w (fderiv ℝ (f b) y v)) ρ +
      directional (hessEntry (smoothedPotential μ ρ) w v) dy y := by
  intro F μ f J
  let P := Set.Ioi (0:ℝ) ×ˢ (Set.univ : Set (V ι))
  let fJ := Function.uncurry f
  let I := ContinuousLinearMap.inr ℝ ℝ (V ι)
  let A := (ContinuousLinearMap.compL ℝ (V ι) (V ι) ℝ) (innerSL ℝ w)
  let Q := (ContinuousLinearMap.apply ℝ ℝ v).comp A
  have hP : IsOpen P := isOpen_Ioi.prod isOpen_univ
  have hP₀ : (ρ,y) ∈ P := ⟨hρ,mem_univ _⟩
  have hF : ContDiffOn ℝ 2 fJ P := actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 2
  have hf (b : ℝ) (z : V ι) (hb : 0 < b) :
      HasFDerivAt fJ (fderiv ℝ fJ (b,z)) (b,z) :=
    (((hF (b,z) ⟨hb,mem_univ _⟩).contDiffAt (hP.mem_nhds ⟨hb,mem_univ _⟩)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hE : J =ᶠ[𝓝 (ρ,y)] fun p => (fderiv ℝ fJ p).comp I := by
    filter_upwards [hP.mem_nhds hP₀] with p hp
    have h := (hf p.1 p.2 hp.1).comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
    exact h.fderiv
  let L := (ContinuousLinearMap.compL ℝ (V ι) (ℝ×V ι) (V ι)).flip I
  have hJ' : HasFDerivAt (fun p => (fderiv ℝ fJ p).comp I)
      (L.comp (fderiv ℝ (fderiv ℝ fJ) (ρ,y))) (ρ,y) :=
    L.hasFDerivAt.comp (ρ,y) (((((hF (ρ,y) hP₀).contDiffAt (hP.mem_nhds hP₀)).fderiv_right
      (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt)
  have hJ := hJ'.congr_of_eventuallyEq hE
  have hK : HasFDerivAt (fun p : ℝ×V ι => Q (J p))
      (Q.comp (fderiv ℝ J (ρ,y))) (ρ,y) :=
    Q.hasFDerivAt.comp (ρ,y) (hJ.differentiableAt.hasFDerivAt)
  have hrJ : HasFDerivAt (fun b : ℝ => (b,y))
      (ContinuousLinearMap.inl ℝ ℝ (V ι)) ρ :=
    (hasFDerivAt_id ρ).prodMk (hasFDerivAt_const y ρ)
  have hyJ : HasFDerivAt (fun z : V ι => (ρ,z)) I y :=
    (hasFDerivAt_const ρ y).prodMk (hasFDerivAt_id y)
  have hρder := hK.comp ρ hrJ
  have hyder := hK.comp y hyJ
  have hRR : deriv (fun b => inner ℝ w (fderiv ℝ (f b) y v)) ρ =
      (Q.comp (fderiv ℝ J (ρ,y))) (1,0) := by
    have hh := hρder.hasDerivAt.deriv
    exact hh
  have hSP : (fun z => Q (J (ρ,z))) = hessEntry (smoothedPotential μ ρ) w v :=
    funext fun z => v13_forceJacobian_entry hk ha hρ hU hsc hLip x₀ hmode z w v
  have hYY : directional (hessEntry (smoothedPotential μ ρ) w v) dy y =
      (Q.comp (fderiv ℝ J (ρ,y))) (0,dy) := by
    unfold directional
    rw [← hSP]
    have hh := congrArg (fun l : V ι→L[ℝ]ℝ => l dy) hyder.fderiv
    exact hh
  change (Q.comp (fderiv ℝ J (ρ,y))) (dr,dy) = _
  rw [hRR,hYY,show ((dr,dy) : ℝ×V ι) = dr • (1,0) + (0,dy) by simp,map_add,map_smul,smul_eq_mul]

omit [DecidableEq ι] in
/-- This operator identity matches the radius-bearing term in
`GainMixedConditional.gainSlopeLin`, prior to applying the moving
center derivative on the right. -/
theorem centerJacobian_derivative_eq_uncurry {f : ℝ→V ι→V ι} {ρ : ℝ} {y : V ι}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (ρ,y)) :
    let J := fun p : ℝ×V ι => fderiv ℝ (f p.1) p.2
    let I := ContinuousLinearMap.inr ℝ ℝ (V ι)
    ∀ P : ℝ×V ι, fderiv ℝ J (ρ,y) P =
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (ρ,y) P).comp I := by
  intro J I P
  let M := fun p : ℝ×V ι => fderiv ℝ (Function.uncurry f) p
  let L := (ContinuousLinearMap.compL ℝ (V ι) (ℝ×V ι) (V ι)).flip I
  have hE : J =ᶠ[𝓝 (ρ,y)] fun p => L (M p) := by
    filter_upwards [hf.eventually (by norm_num)] with p hp
    have hI : HasFDerivAt (fun z : V ι => (p.1,z)) I p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have h := (hp.differentiableAt (by norm_num)).hasFDerivAt.comp p.2 hI
    exact h.fderiv
  have hAt : HasFDerivAt (fun p => L (M p)) (L.comp (fderiv ℝ M (ρ,y))) (ρ,y) :=
    L.hasFDerivAt.comp (ρ,y) ((hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [(hAt.congr_of_eventuallyEq hE).fderiv]
  rfl

/-- A right composition only costs its operator norm. No derivative of
the center-read matrix needs to go inside the weighted divergence. -/
theorem tested_comp_adjoint_square_le (B C : V ι→L[ℝ]V ι) (w : V ι) :
    ‖ContinuousLinearMap.adjoint (C.comp B) w‖^2 ≤
      ‖B‖^2 * ∑ i : ι, (inner ℝ w (C (basisDir i)))^2 := by
  have hSq : ‖ContinuousLinearMap.adjoint C w‖^2 =
      ∑ i : ι, (inner ℝ w (C (basisDir i)))^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply sum_congr rfl
    intro i _
    congr 1
    have hCoord : inner ℝ (ContinuousLinearMap.adjoint C w) (basisDir i) =
        (ContinuousLinearMap.adjoint C w).ofLp i := by
      unfold basisDir
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [← hCoord,real_inner_comm,ContinuousLinearMap.adjoint_inner_right,real_inner_comm]
  rw [← hSq,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  simpa only [ContinuousLinearMap.adjoint.norm_map] using
    (ContinuousLinearMap.adjoint B).le_opNorm (ContinuousLinearMap.adjoint C w)

theorem integrated_tested_comp_bound {ν : Measure (V ι)}
    {B C : V ι→V ι→L[ℝ]V ι} {w : V ι} {K : ℝ} (_hK : 0≤K)
    (hn : ∀ z, ‖B z‖ ≤ K)
    (hI : ∀ i, Integrable (fun z => (inner ℝ w (C z (basisDir i)))^2) ν) :
    (∫ z, ‖ContinuousLinearMap.adjoint ((C z).comp (B z)) w‖^2 ∂ν) ≤
      K^2 * ∑ i : ι, ∫ z, (inner ℝ w (C z (basisDir i)))^2 ∂ν := by
  rw [← integral_finsetSum univ (fun i _ => hI i),← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
    ((integrable_finsetSum univ (fun i _ => hI i)).const_mul _)
  exact ae_of_all _ fun z => (tested_comp_adjoint_square_le (B z) (C z) w).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hn z) 2)
      (sum_nonneg fun i _ => sq_nonneg _))


end
end ColdStartV13.GainHeatNormalizedOperator
