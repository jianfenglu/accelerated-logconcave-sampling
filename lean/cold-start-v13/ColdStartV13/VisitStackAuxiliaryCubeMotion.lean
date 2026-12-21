import ColdStartV13.VisitFreshLiteralPair
import ColdStartV13.VisitLocalMomentumTableEnergy
import ColdStartV13.VisitLocalOutputTableEnergy
import ColdStartV13.VisitStackAuxiliaryPreadjoint

namespace ColdStartV13.VisitStackAuxiliaryCubeMotion
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitGrid ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.LocalZeroGainCoordinates
open ColdStartV13.VisitLocalOutputTableEnergy
open ColdStartV13.VisitStackAuxiliaryPreadjoint
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.ClockTableHessian
open ColdStartV13.LocalZeroGainBlock ColdStartV13.SmoothGibbsCurvature
open scoped ContDiff BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "M" => Marks X

/-- Both actual auxiliary pair correction rows tested in the only
input direction left by coefficient motion. This is the true
same-state cube Hessian price and the protected physical radius. -/
theorem current {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr₁ : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x)
    (x : X) (u : Times) (z : B) (v : X) :
    let p := s*A
    let a := Precision.a A K
    let q := Precision.q A K
    let _L := (Precision.bits A K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let Θ := fun w : B=>w+correction F hr hr₁ u x w
    let H := tableEnergy μ F hr hr₁ x (WithLp.toLp 2 z)
    DifferentiableAt ℝ Θ z ∧
      ‖fderiv ℝ Θ z (0,v)-(0,v)‖ ≤ r*(4*rowBound p q)*Real.sqrt (a*H v) := by
  intro p a q L F μ Θ H
  let w := pairWeights p r q L u
  let I := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  let Q := fun b (z : M)=>∑ j,w b j • localFibreQ F hr hr₁ x z j
  have hJ := scheduled_row_inputs hA hK hdy hCut
  have hw := pair_weights_le hr hr₁ F.q_pos F.q_ceil F.L_floor hJ.2.2.2.2.1 hJ.2.2.2.2.2.1 u
  have ha : 0<a := Precision.a_pos (by omega)
  have hBoth : F.force=(fun t=>meanForce μ (scaledPotential U a) t) ∧
      (F.lip:ℝ)=a ∧ (F.localBound:ℝ)=rowBound p q := by
    unfold F ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut=hD
    rcases hD with ⟨_,_,_,_,_,_,_⟩
    exact ⟨rfl,rfl,rfl⟩
  have hSmall : a*(F.localBound:ℝ)≤1/2 := by
    rw [hBoth.2.2]
    exact (scheduled_local_residual_constant hA hK hdy hCut).trans (by norm_num)
  have hF (t : ℝ) (ht : 0<t) (_ : t≤1) : ContDiff ℝ 1 (F.force t) := by
    rw [hBoth.1]
    exact actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode t ht 1
  have hTo : ContDiff ℝ 1 (fun z : M=>(x,z.ofLp)) :=
    contDiff_const.prodMk (WithLp.prodContinuousLinearEquiv 2 ℝ X X).contDiff
  have hQ (b : Bool) : ContDiff ℝ 1 (Q b) := by
    change ContDiff ℝ 1 (fun z : M=>∑ j : Cube p,w b j • localFibreQ F hr hr₁ x z j)
    exact ContDiff.sum (s:=Finset.univ) (f:=fun j (z : M)=>w b j • localFibreQ F hr hr₁ x z j)
      (fun j _=>((actualForce_contDiff F hr hr₁ hF one_ne_zero j).comp hTo).const_smul (w b j))
  have he : Θ=fun w : B=>w+(Q false (I w),Q true (I w)) := rfl
  have hΘ : DifferentiableAt ℝ Θ z := by
    rw [he]
    exact differentiableAt_id.add ((((hQ false).differentiable one_ne_zero _).comp z I.differentiableAt).prodMk
      (((hQ true).differentiable one_ne_zero _).comp z I.differentiableAt))
  refine ⟨hΘ,?_⟩
  have hD (b : Bool) : ‖fderiv ℝ (Q b) (I z) (I (0,v))‖≤
      r*(4*rowBound p q)*Real.sqrt (a*H v) := by
    have h := (physical_local_read_first_energy hk ha hr hr₁ hU hsc hLip x₀ hmode F
      (congrFun hBoth.1) hBoth.2.1.le hSmall x (w b) (I z)).2.1 (I (0,v))
    have hZ : H 0=0 := by simp [H,tableEnergy,smoothHessian]
    change _≤(4*r*(∑j,|w b j|))*Real.sqrt (a*(H 0+H v)) at h
    rw [hZ,zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by rw [show r*(4*rowBound p q)=4*r*rowBound p q by ring]
          exact mul_le_mul_of_nonneg_left (hw b) (by positivity))
      (Real.sqrt_nonneg _))
  have hL := (((hQ false).differentiable one_ne_zero _).hasFDerivAt.comp z I.hasFDerivAt).prodMk
    (((hQ true).differentiable one_ne_zero _).hasFDerivAt.comp z I.hasFDerivAt)
  have hK := ((hasFDerivAt_id (𝕜:=ℝ) z).add hL).fderiv
  have hFun : Θ=(id+fun w : B=>((Q false ∘ I) w,(Q true ∘ I) w)) := by
    funext w
    exact congrFun he w
  rw [hFun,hK]
  simp only [_root_.add_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply,add_sub_cancel_left,Prod.norm_def]
  exact max_le (hD false) (hD true)
end
end ColdStartV13.VisitStackAuxiliaryCubeMotion
#print axioms ColdStartV13.VisitStackAuxiliaryCubeMotion.current
