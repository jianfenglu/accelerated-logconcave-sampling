import ColdStartV13.VisitGainTimeInitialSideMultiplier
import ColdStartV13.VisitGainTimeInitialInversePath
import ColdStartV13.VisitGainTimeInitialRootInverseIdentity
import ColdStartV13.VisitStackInitialInverseWeighted
import ColdStartV13.VisitStackPureGlobalFirst
import ColdStartV13.VisitMeanForcePressureGeometry

/-! Price the native initial inverse-root matrix differentiated while
holding the observed retained array fixed. The extra H_N quadratic form
is charged to the original active initial Hessian bank, with no d factor. -/
namespace ColdStartV13.VisitGainTimeInitialWeightedSide
open Set Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock twoBlock_fst twoBlock_snd)
open ColdStartV13.ImplicitRowBlockHessian (blockReference)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitInitialPhysicalCotangent (initial_is_b)
open ColdStartV13.VisitFreshChartControls (initial_control)
open ColdStartV13.VisitStackInitialInverseWeighted (physical_initial_inverse_weighted)
open ColdStartV13.VisitStackInitialInverseOperator (score_reg scheduled_initial_small)
open ColdStartV13.VisitStackNativeInitialJoint (paddedCorrection)
open ColdStartV13.VisitStackInitialWeightConnector (root_weight include_norm_le)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.VisitStackPureGlobalFirst (init_nonneg)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitInverseScoreBanks (score)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.ImplicitRowBlockLift (includeBlock projectBlock)
open ColdStartV13.VisitInitialFejerSupport (activeRoots)
open ColdStartV13.ComparisonTableTree (rootRadius)
open ColdStartV13.ForceMixing (smoothHessian)
open ColdStartV13.VisitGainTimeInitialSideMultiplier (multiplier linear_read)
open ColdStartV13.VisitGainTimeInitialRootInverseIdentity (inverse_form)
open ColdStartV13.VisitGainTimeInitialInversePath (weighted_path)
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => ColdStartV13.GaussianSobolev.V (Bool×Fin d)

theorem derivative (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (D : X→X≃X) (hD : ∀x z,D x z=B C.frame t x z)
    (hS : ContDiff ℝ 3 (fun y : X×X=>D y.1 y.2))
    (hI : ContDiff ℝ 3 (fun y : X×X=>(D y.1).symm y.2))
    {s : ℝ} (hs : 0≤s) (x w v : X) {J : Type} [Fintype J] (e : OrthonormalBasis J ℝ X) :
    let N := multiplier D s w
    let H := initialGram C.frame (prior C) (x,(D x).symm w) v v
    hsSq e (fderiv ℝ (fun y=>(N y).adjoint v) x)≤256*s^2*(12*priceC C.q)^2*C.a*H := by
  intro N H
  have hA : 90≤C.A := by have := C.hA; omega
  have ht2 : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  let θ (x : X) : X≃ᵐX :=
    ⟨D x,((hS.continuous.comp (continuous_const.prodMk continuous_id)).measurable),
      ((hI.continuous.comp (continuous_const.prodMk continuous_id)).measurable)⟩
  obtain ⟨_,hChart⟩ := initial_control hA C.k16 (show C.k=2^C.s from rfl) C.cut C.hk C.hsc C.hU
    C.hlip C.x₀ C.hmode (2*t) ht2 θ
      (fun x z=>(hD x z).trans (initial_is_b C.frame C.p1 t x z).symm)
  let α : X→W := fun y=>twoBlock (y,(D y).symm w)
  have hS₁ := hS.differentiable (by norm_num)
  have hI₁ := hI.differentiable (by norm_num)
  obtain ⟨hα,hα16⟩ : DifferentiableAt ℝ α x ∧ ‖fderiv ℝ α x‖≤16 :=
    weighted_path D hS₁ hI₁ hChart x w
  let P := fderiv ℝ (paddedCorrection C.frame t)
  obtain ⟨_,hP,hsmall⟩ := scheduled_initial_small hA C.k16
    (show C.k=2^C.s from rfl) C.cut C.hk C.hU C.hsc C.hlip C.x₀ C.hmode ht
  let I := includeBlock (ι:=Fin d) true
  let M := score P 1
  let F : X→W := fun y=>M (α y) (I v)
  let A := ((ContinuousLinearMap.apply ℝ W (I v)).comp (fderiv ℝ M (α x))).comp (fderiv ℝ α x)
  have hM : DifferentiableAt ℝ M (α x) := (score_reg P hP hsmall).differentiable (by norm_num) _
  have hF : HasFDerivAt F A x :=
    (ContinuousLinearMap.apply ℝ W (I v)).hasFDerivAt.comp x (hM.hasFDerivAt.comp x hα.hasFDerivAt)
  have hN (y : X) : (N y).adjoint v=s • (I.adjoint (F y)+v) := by
    have hN' : N y=s • fderiv ℝ (D y).symm w := by
      apply ContinuousLinearMap.ext
      exact linear_read D hI s y w
    have hi := inverse_form C ht D hD hS₁ hI₁ y w v
    change I.adjoint (F y)=(fderiv ℝ (D y).symm w).adjoint v-v at hi
    rw [hN',hi,sub_add_cancel]
    change ((adjoint.toContinuousLinearEquiv : (X→L[ℝ]X)≃L[ℝ](X→L[ℝ]X))
      (s • fderiv ℝ (D y).symm w)) v=_
    rw [map_smul,smul_apply]
    rfl
  have hFD : fderiv ℝ (fun y=>(N y).adjoint v) x=s • I.adjoint.comp A := by
    rw [show (fun y=>(N y).adjoint v)=fun y=>s • (I.adjoint (F y)+v) from funext hN]
    exact (((I.adjoint.hasFDerivAt.comp x hF).add_const v).const_smul s).fderiv
  have hIop : ‖I.adjoint‖≤1 := by
    rw [adjoint.norm_map]
    exact include_norm_le true
  have hStep : hsSq e (s • I.adjoint.comp A)≤s^2*hsSq e A := by
    unfold hsSq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [smul_apply,comp_apply,norm_smul,Real.norm_of_nonneg hs,mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg s)
    exact (I.adjoint.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hIop)
  have hTest := (physical_initial_inverse_weighted hA C.k16
    (show C.k=2^C.s from rfl) C.cut C.hk C.hU C.hsc C.hlip C.x₀ C.hmode ht (α x)).2 e
      (fderiv ℝ α x) (I v)
  let weight := blockReference (fun z=> (∑ j ∈ activeRoots C.p,
    smoothHessian (prior C) (rootRadius C.p j)
      (C.frame.rootSolve (projectBlock false (α x)) (projectBlock true (α x)) j)
      (WithLp.toLp 2 z) (WithLp.toLp 2 z))/C.a) (fun k=>I v k)
  change hsSq e A≤‖fderiv ℝ α x‖^2*(12*priceC C.q*C.a)^2*(Real.sqrt weight)^2 at hTest
  have hW' : weight=H/C.a :=
    root_weight C.frame (prior C) C.a (x,(D x).symm w) v
  have hH : 0≤H := init_nonneg C.hk C.pars.1 (C.hU.differentiable one_ne_zero)
    C.hsc C.hlip C.x₀ C.hmode C.frame _ _
  rw [hW',Real.sq_sqrt (div_nonneg hH C.pars.1.le)] at hTest
  have hAlg : (12*priceC C.q*C.a)^2*(H/C.a)=(12*priceC C.q)^2*C.a*H := by
    field_simp [C.pars.1.ne']
  rw [mul_assoc,hAlg] at hTest
  rw [hFD]
  refine hStep.trans ((mul_le_mul_of_nonneg_left hTest (sq_nonneg s)).trans ?_)
  calc
    _ ≤ s^2*(16^2*((12*priceC C.q)^2*C.a*H)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hα16 2)
        (mul_nonneg (mul_nonneg (sq_nonneg _) C.pars.1.le) hH)) (sq_nonneg s)
    _ = _ := by ring

#print axioms derivative
end
end ColdStartV13.VisitGainTimeInitialWeightedSide
