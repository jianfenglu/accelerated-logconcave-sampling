import ColdStartV13.VisitGainTimeInitialInversePath
import ColdStartV13.VisitGainTimeInitialSideMultiplier

/-! Explicit constant 10 for the inverse of the actual old initial
array chart, also when the ambient padded array is very large. The
original active root is replaced in its isometric projection; all
unused coordinate directions are unchanged. -/
namespace ColdStartV13.VisitGainTimeInitialFullInversePrice
open Set InnerProductSpace ContinuousLinearMap
open scoped NNReal
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitFullArrayChart (rowEquiv replaceRow)
open ColdStartV13.VisitGainTimeInitialInversePath (pair inverse)
open ColdStartV13.VisitFreshOutputEnergy (liftMap norm_liftMap)
open ColdStartV13.VisitFreshPiola (jac)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

theorem actual (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (D : X→X≃X) (hS : Differentiable ℝ (fun y : X×X=>D y.1 y.2))
    (hI : Differentiable ℝ (fun y : X×X=>(D y.1).symm y.2))
    (hChart : ∀z : X×X,0<(jac (fun y : X×X=>D y.1 y.2) z).det ∧
      ‖Ring.inverse (jac (fun y : X×X=>D y.1 y.2) z)‖≤2 ∧
      ‖fderiv ℝ (fun y : X×X=>D y.1 y.2) z‖≤3) :
    LipschitzWith (10:NNReal) (rowEquiv R hR D).symm := by
  let P₁ := fst ℝ X A
  let P₂ := snd ℝ X A
  let P := P₁.prod (R.adjoint.comp P₂)
  let I := (inr ℝ X A).comp R
  let B := R.adjoint.comp P₂
  let G := fun y : X×X=>(D y.1).symm y.2
  let U := (rowEquiv R hR D).symm
  have hRW := (R.norm_map_iff_adjoint_comp_self).2 hR
  have hRn : ‖R‖≤1 := opNorm_le_bound _ zero_le_one (fun x=>by rw [hRW,one_mul])
  have hRa : ‖R.adjoint‖≤1 := by rwa [adjoint.norm_map]
  have hBn : ‖B‖≤1 := (opNorm_comp_le _ _).trans
    (by simpa using mul_le_mul hRa (ContinuousLinearMap.norm_snd_le ℝ X A) (norm_nonneg _) zero_le_one)
  have hIn : ‖I‖≤1 := (opNorm_comp_le _ _).trans
    (by simpa using mul_le_mul (norm_inr_le_one ℝ X A) hRn (norm_nonneg _) zero_le_one)
  have hPn : ‖P‖≤1 := by
    change ‖P₁.prod B‖≤1
    rw [opNorm_prod,Prod.norm_def]
    exact max_le (ContinuousLinearMap.norm_fst_le ℝ X A) hBn
  have hGn (y : X×X) : ‖fderiv ℝ G y‖≤8 := by
    let z: X×X := (y.1,(D y.1).symm y.2)
    have h := inverse D hS hI y.1 z.2 (hChart z).1.ne'
    change fderiv ℝ (pair D).symm (y.1,D y.1 ((D y.1).symm y.2))=
      liftMap (fun q : X×X=>D q.1 q.2) z at h
    rw [Equiv.apply_symm_apply,Prod.eta] at h
    have hi : Differentiable ℝ (pair D).symm := differentiable_fst.prodMk hI
    have hGeq : fderiv ℝ G y=(snd ℝ X X).comp (fderiv ℝ (pair D).symm y) :=
      ((snd ℝ X X).hasFDerivAt.comp y (hi y).hasFDerivAt).fderiv
    rw [hGeq,h]
    exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ X X)).trans
      (norm_liftMap _ z (hChart z).2.2 (hChart z).2.1))
  have hU : (U:S→S)=fun z=>z+I (G (P z)-B z) := by
    funext z
    apply Prod.ext
    · change z.1=z.1+0
      exact (add_zero z.1).symm
    · rfl
  rw [hU]
  have hLipG : LipschitzWith (8:NNReal) G :=
    lipschitzWith_of_nnnorm_fderiv_le hI (fun y=>NNReal.coe_le_coe.mp (hGn y))
  have H := LipschitzWith.id.add (I.lipschitzWith.comp ((hLipG.comp P.lipschitzWith).sub B.lipschitzWith))
  refine H.weaken ?_
  apply NNReal.coe_le_coe.mp
  push_cast
  have hBP : 8*‖P‖+‖B‖≤9 := by linarith
  nlinarith only [hBP,mul_nonneg (sub_nonneg.mpr hIn) (show 0≤8*‖P‖+‖B‖ by positivity)]

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialFullInversePrice
