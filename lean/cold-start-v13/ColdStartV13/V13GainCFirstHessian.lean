import ColdStartV13.V13GainCFirstForce
import ColdStartV13.RegSpaceEuclideanCaps
import ColdStartV13.ImplicitRowKernelBlocks

/-!
# Actual first two-cut bound of the composed positive-width Hessian

Work with the same source normalization h=rρ. The normalized
posterior second Fréchet tensor has cap 8a. Composing its first
Jacobian with the actual normalized center costs at most 3/ρ.
The scalar ρ acts only on the exterior derivative slot.
-/
namespace ColdStartV13.V13GainCFirstHessian

open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.GibbsCurvature ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowKernelBlocks
open ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowPhysicalScale
open ColdStartV13.RegSpaceEuclideanCaps
open ColdStartV13.V13GainCFirstCalculus ColdStartV13.V13GainCFirstSource ColdStartV13.V13GainCFirstForce
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev I := Option Bool×ι

def padHessian (out : Option Bool) (F : V ι→ℝ) (w : ℝ) (Y : V (I (ι:=ι))→V ι) :
    V (I (ι:=ι))→Endo (I (ι:=ι)) :=
  fun x=>(includeBlock out).comp ((fderiv ℝ (posteriorForce F w) (Y x)).comp (projectBlock out))

set_option maxHeartbeats 1750000 in
/-- At one actual positive-width path row, differentiate the genuine
physical Hessian composed with its center. There is no independently
assumed Hessian derivative split. -/
theorem actual_composed_H_firstCuts
    {U : V ι→ℝ} {κ : ℝ} {a : NNReal} {r ρ w : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hρ : 0<ρ) (hw : r*ρ≤w) (hw₁ : w≤1)
    (hsc : StrongConvexOn univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (out : Option Bool) (Y : V (I (ι:=ι))→V ι) (hY : Differentiable ℝ Y) (x : V (I (ι:=ι)))
    (hYn : ‖fderiv ℝ Y x‖≤3*r) :
    Differentiable ℝ (padHessian out (scaledPotential U a) w Y) ∧
      firstCuts ρ (padHessian out (scaledPotential U a) w Y) x (24*(a:ℝ)) := by
  let F := scaledPotential U a
  let h := r*ρ
  let P := posteriorForce F w
  let nP := fun z : V ι=>h⁻¹ • P (h • z)
  let A := liftForce out nP
  let T := fun y=>h⁻¹ • includeBlock out (Y y)
  have hh : 0<h := mul_pos hr hρ
  have hw' : 0<w := hh.trans_le hw
  have hL := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hdU a hLip
  have hdF : Differentiable ℝ F :=
    hdU.comp (show Differentiable ℝ (fun v : V ι=>Real.sqrt (a:ℝ) • v) by fun_prop)
  have hFc : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.mpr ⟨hdF,hL.continuous⟩
  have hZ : Integrable (fun y=>Real.exp (-F y)) volume :=
    scaled_integrable (show (0:ℝ)<a from ha)
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hdU.continuous x₀ hmode)
  have hP : ContDiff ℝ ω P := posteriorForce_contDiff F ha hFc hL hZ hw'
  have hs : ContDiff ℝ ω (fun z : V ι=>h • z) := by fun_prop
  have hnP : ContDiff ℝ ω nP := (hP.comp hs).const_smul _
  have hA := liftForce_contDiff out nP hnP
  have hD : Differentiable ℝ (fderiv ℝ A) := (hA.fderiv_right (m:=ω) (by simp)).differentiable (by simp)
  have hT : Differentiable ℝ T := ((includeBlock out).differentiable.comp hY).const_smul h⁻¹
  have he (y : V (I (ι:=ι))) : (fderiv ℝ A ∘ T) y=padHessian out F w Y y := by
    let L := h • projectBlock (ι:=ι) out
    let M := h⁻¹ • includeBlock (ι:=ι) out
    have heA : A=M ∘ P ∘ L := by
      funext z
      simp [A,liftForce,nP,L,M,map_smul]
    have hLT : L (T y)=Y y := by
      simp [L,T,map_smul,project_includeBlock,smul_smul,hh.ne']
    have hPder := (hP.differentiable (by simp) (L (T y))).hasFDerivAt
    change fderiv ℝ A (T y)=_
    rw [heA,(M.hasFDerivAt.comp (T y) (hPder.comp (T y) L.hasFDerivAt)).fderiv,
      hLT]
    ext1 v
    simp [padHessian,P,L,M,smul_smul,hh.ne']
  have he' : fderiv ℝ A ∘ T=padHessian out F w Y := funext he
  refine ⟨he' ▸ hD.comp hT,?_⟩
  have hn := normalized_posteriorForce_euclidean_caps hk ha hh hw hw₁ hsc hdU hLip
    x₀ hmode (projectBlock out (T x)) (n:=2) (by decide)
  have hAC := liftForce_euclidean_controls out nP hnP (T x) 2 (by positivity) hn.1 hn.2
  have hW := (scaled_controls hAC.1 hAC.2 (a:=2*ρ) (by positivity)).2
  rw [← coeffTensor_smul,show (2*ρ) • jet A (T x) 2=ρ • iteratedFDeriv ℝ 2 A (T x) by
    rw [jet,smul_smul]; norm_num [Nat.factorial]; rw [show 2*ρ*(1/2:ℝ)=ρ by ring]] at hW
  have hV := firstCuts_of_second_force A ρ (T x) hW
  have hTn : ‖fderiv ℝ T x‖≤3/ρ := by
    have hDer : fderiv ℝ T x = (h⁻¹ • includeBlock out).comp (fderiv ℝ Y x) := by
      have hder := (((includeBlock out).hasFDerivAt.comp x (hY x).hasFDerivAt).const_smul h⁻¹).fderiv
      rw [show fderiv ℝ T x = _ from hder]
      ext1 v
      rfl
    rw [hDer]
    have hI : ‖includeBlock (ι:=ι) out‖≤1 := by
      apply opNorm_le_bound _ zero_le_one
      intro v
      rw [includeBlock_norm,one_mul]
    calc
      _ ≤ ‖h⁻¹ • includeBlock (ι:=ι) out‖*‖fderiv ℝ Y x‖ := opNorm_comp_le _ _
      _ ≤ (h⁻¹*1)*(3*r) := by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
        gcongr
      _ = _ := by dsimp [h]; field_simp
  have hEnd := firstCuts_precomp (hD (T x)) (hT x)
    (show 0≤2*ρ*((a:ℝ)*2^2) by positivity) (show 0≤3/ρ by positivity) hV hTn
  rw [he'] at hEnd
  convert hEnd using 1
  field_simp
  ring

end
end ColdStartV13.V13GainCFirstHessian
