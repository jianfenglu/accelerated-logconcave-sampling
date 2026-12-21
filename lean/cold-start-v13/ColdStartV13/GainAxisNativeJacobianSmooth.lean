import ColdStartV13.GainAxisNativeJacobian

/-! Exact removal of the padded output and affine input shift for
the native two-argument moving Jacobian. -/
namespace ColdStartV13.GainAxisNativeJacobianSmooth

open Finset ColdStartV13.CumulantMajorant ColdStartV13.GaussianSobolev
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.GainAxisTestedRestriction ColdStartV13.GainAxisJacobianEnergy
open ColdStartV13.GainAxisNativeJacobian
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => V (Option Unit×ι)
local notation "W" => V ι

omit [DecidableEq ι] in
private theorem project_other (b d : Option Unit) (h : b≠d) (v : W) :
    projectBlock b (includeBlock d v)=0 := by
  apply PiLp.ext
  intro i
  simp [h]

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
/-- The true center/noise Jacobian is differentiable as an operator
without assuming independent regularity for its entries. -/
theorem native_jacobian_differentiable (G : W→W→W) (o q : Option Unit) (x w : W)
    (hf : ContDiff ℝ 2 (padded G o)) : DifferentiableAt ℝ (nativeJac G q x) w := by
  let f := padded G o
  let c : X := includeBlock none x
  let N : W→L[ℝ]X := includeBlock (some ())
  let B : W→L[ℝ]X := includeBlock q
  let F := fun u v : W => f (c+N u+B v)
  let J := fun u : W => fderiv ℝ (F u) 0
  let L := (ContinuousLinearMap.compL ℝ W X W) (projectBlock o)
  have hF (u : W) : DifferentiableAt ℝ (F u) 0 := by
    apply (hf.differentiable (by norm_num) _).comp
    exact (B.hasFDerivAt.const_add (c+N u)).differentiableAt
  have hL (u : W) : nativeJac G q x u=L (J u) := by
    have hd := (projectBlock (ι:=ι) o).hasFDerivAt.comp 0 (hF u).hasFDerivAt
    have hd' := hd.fderiv
    change fderiv ℝ (fun v=>projectBlock o (F u v)) 0=L (J u) at hd'
    rw [← hd']
    cases q with
    | none =>
      have he : (fun v=>projectBlock o (F u v)) = fun v=>G (x+v) u := by
        funext v
        simp [F,f,padded,c,N,B,project_other]
      rw [he,nativeJac]
      simpa only [add_zero] using (fderiv_comp_add_left (𝕜:=ℝ) (f:=fun v=>G v u) (x:=0) x).symm
    | some q =>
      cases q
      have he : (fun v=>projectBlock o (F u v)) = fun v=>G x (u+v) := by
        funext v
        simp [F,f,padded,c,N,B,project_other]
      rw [he,nativeJac]
      simpa only [add_zero] using (fderiv_comp_add_left (𝕜:=ℝ) (f:=G x) (x:=0) u).symm
  have hJread (u : W) : J u=(fderiv ℝ f (c+N u)).comp B := by
    have hQ : HasFDerivAt (fun v : W=>c+N u+B v) B 0 := B.hasFDerivAt.const_add (c+N u)
    have h := (hf.differentiable (by norm_num) _).hasFDerivAt.comp 0 hQ
    simpa [J,F,Function.comp_def] using h.fderiv
  have hJ : DifferentiableAt ℝ J w := by
    rw [funext hJread]
    have h₁ : DifferentiableAt ℝ (fun u : W=>fderiv ℝ f (c+N u)) w :=
      ((hf.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero _).comp
        w (N.hasFDerivAt.const_add c).differentiableAt
    exact h₁.clm_comp (differentiableAt_const B)
  rw [show nativeJac G q x=L ∘ J from funext hL]
  exact L.differentiableAt.comp w hJ

/-- Finite columns determine the operator field's full C^n regularity. -/
theorem contDiff_of_columns (M : W→W→L[ℝ]W) {n : WithTop ℕ∞}
    (hM : ∀ j : ι, ContDiff ℝ n (fun w=>M w (basisDir j))) : ContDiff ℝ n M := by
  let B := fun j : ι=>EuclideanSpace.proj (𝕜:=ℝ) j
  let L := fun j : ι=>ContinuousLinearMap.smulRightL ℝ W W (B j)
  have hBasis (v : W) : ∑ j,v j • basisDir j=v := by
    apply PiLp.ext
    intro j
    change (PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) j) (∑ i,v i • basisDir i)=v j
    rw [map_sum,sum_eq_single j]
    · simp [basisDir,EuclideanSpace.single]
    · intro i _ hi
      simp [basisDir,EuclideanSpace.single,Ne.symm hi]
    · simp
  have hEq : M=fun w=>∑ j,L j (M w (basisDir j)) := by
    funext w
    apply ContinuousLinearMap.ext
    intro v
    nth_rw 1 [← hBasis v]
    simp [L,B,ContinuousLinearMap.smulRight_apply,map_sum,map_smul]
  rw [hEq]
  exact ContDiff.sum (s:=univ) (fun j _=>(L j).contDiff.comp (hM j))

end
end ColdStartV13.GainAxisNativeJacobianSmooth
