import ColdStartV13.GainAxisAdjointEnergy
import ColdStartV13.GainAxisNativeJacobian

/-! Exact removal of the padded output and affine input shift for
the native two-argument moving Jacobian. -/
namespace ColdStartV13.GainAxisNativeAdjoint

open Finset ColdStartV13.CumulantMajorant ColdStartV13.GaussianSobolev
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.GainAxisTestedRestriction ColdStartV13.GainAxisJacobianEnergy
open ColdStartV13.GainAxisAdjointEnergy ColdStartV13.GainAxisNativeJacobian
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

set_option maxHeartbeats 800000 in
/-- The genuine padded-to-native derivative read, valid for either
the center or Gaussian column block. -/
theorem native_jacobian_read (G : W→W→W) (o q : Option Unit) (x w : W)
    (hf : ContDiff ℝ 2 (padded G o)) :
    let J := fun u : W => fderiv ℝ (fun v : W => padded G o
      (includeBlock none x+includeBlock (some ()) u+includeBlock q v)) 0
    ∀ i l z, fderiv ℝ (nativeJac G q x) w (basisDir l) z i =
      fderiv ℝ J w (basisDir l) z (o,i) := by
  intro J₀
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
  have hNative : fderiv ℝ (nativeJac G q x) w = L.comp (fderiv ℝ J w) := by
    rw [show nativeJac G q x=L ∘ J from funext hL]
    exact (L.hasFDerivAt.comp w hJ.hasFDerivAt).fderiv
  have hi (i l : ι) (z : W) :
      fderiv ℝ (nativeJac G q x) w (basisDir l) z i =
        fderiv ℝ J w (basisDir l) z (o,i) := by rw [hNative]; rfl
  exact hi

set_option maxHeartbeats 800000 in
/-- The path variable is always Gaussian W; choose q=none for DC and
q=some () for DJ in the same actual inverse-variation formula. -/
theorem native_jacobian_adjoint_hs (G : W→W→W) (o q : Option Unit) (x w z : W) {K : ℝ}
    (hf : ContDiff ℝ 2 (padded G o))
    (hK : allTests (restrictSlots (coeffTensor (iteratedFDeriv ℝ 2 (padded G o)
      (includeBlock none x+includeBlock (some ()) w))) (blockSlots o (some ()) q))
      (fun _ v=>Real.sqrt (energy v)) K) :
    (∑ l,∑ j, (∑ i,z i*(fderiv ℝ (nativeJac G q x) w (basisDir l) (basisDir j) i))^2) ≤
      K^2*energy (fun j=>z j) := by
  simp_rw [native_jacobian_read G o q x w hf]
  exact jacobian_read_adjoint_hs _ hf (includeBlock none x) o (some ()) q w z hK

end
end ColdStartV13.GainAxisNativeAdjoint
