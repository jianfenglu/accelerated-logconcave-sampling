import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialNativeAugmentedHessian
import ColdStartV13.VisitStackPureInitialRowPrice
import ColdStartV13.SmoothGibbsCurvature
import ColdStartV13.V0808InitialNativePhysicalGeometry
import ColdStartV13.V0808InitialNativeRootInverseIdentity
import ColdStartV13.VisitStackInitialInverseWeighted

/-! The complete actual first-root H_N square control, including the
tested derivative of the native inverse at fixed retained root. Exact
physical inverse and true chart are reused, and the normalized PSD root
is the already named original operator. No moment or probability input. -/


/-! Price the native initial inverse-root matrix differentiated while
holding the observed retained array fixed. The extra H_N quadratic form
is charged to the original active initial Hessian bank, with no d factor. -/
namespace ColdStartV13.V0808InitialNativeInitialBank
open Set Finset MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram initialGram_read)
noncomputable section
variable {d p : ℕ} {q L : ℝ}
local notation "E" => Space d
theorem init_nonneg {U : E→ℝ} {κ a : ℝ} (hk : 1≤κ) (ha : 0<a)
    (hU : Differentiable ℝ U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (F : Frame p q L E) (u : E×E) (z : E) :
    0 ≤ initialGram F (gibbs (scaledPotential U a)) u z z := by
  rw [initialGram_read]
  apply sum_nonneg
  intro i _
  have h := rootRadius_bounds p i
  have hκ : 0<κ := by linarith
  have hp := (v13_normalized_posterior_curvature hk ha h.1 h.2 hsc hU hLip x₀ hmode).2.1
    (F.rootSolve u.1 u.2 i) z
  exact (show 0≤a/(κ+a)*‖z‖^2 by positivity).trans hp.1

end
end ColdStartV13.V0808InitialNativeInitialBank

namespace ColdStartV13.V0808InitialNativeWeightedSide
open Set Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock twoBlock_fst twoBlock_snd)
open ColdStartV13.ImplicitRowBlockHessian (blockReference)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitInitialPhysicalCotangent (initial_is_b)
open ColdStartV13.V0808InitialNativeInverseCore (initial_control)
open ColdStartV13.VisitStackInitialInverseWeighted (physical_initial_inverse_weighted)
open ColdStartV13.VisitStackInitialInverseOperator (score_reg scheduled_initial_small)
open ColdStartV13.VisitStackNativeInitialJoint (paddedCorrection)
open ColdStartV13.VisitStackInitialWeightConnector (root_weight include_norm_le)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.V0808InitialNativeInitialBank (init_nonneg)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitInverseScoreBanks (score)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.ImplicitRowBlockLift (includeBlock projectBlock)
open ColdStartV13.VisitInitialFejerSupport (activeRoots)
open ColdStartV13.ComparisonTableTree (rootRadius)
open ColdStartV13.ForceMixing (smoothHessian)
open ColdStartV13.V0808InitialNativeMultiplier (multiplier linear_read)
open ColdStartV13.V0808InitialNativeRootInverseIdentity (inverse_form)
open ColdStartV13.V0808InitialNativeInversePath (weighted_path)
open ColdStartV13.V0808InitialNativePrior (prior)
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
end ColdStartV13.V0808InitialNativeWeightedSide

#assert_standard_axioms ColdStartV13.V0808InitialNativeWeightedSide.derivative

/-! Original conditional form H_N ≤ H_* (at the actual retained heat
center) plus the dimension-free multiplier derivative charge. Both
terms use exactly the same fitted root inverse. -/
namespace ColdStartV13.V0808InitialNativeAugmentedPrice
open Set InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.V0808InitialNativeInitialBank (init_nonneg)
open ColdStartV13.V0808InitialNativePrior (prior)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.V0808InitialNativeAugmentedHessian (hNPos)
open ColdStartV13.V0808InitialNativeAugmentedHessian (std)
open ColdStartV13.V0808InitialNativeMultiplier (multiplier)
open ColdStartV13.V0808InitialNativeSideHeat (potential)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    ∃ D : X→X≃X, (∀ x z,D x z=B C.frame t x z) ∧
      ∀ s∈Icc (0:ℝ) (1/16),∀ w : X,
        let N := multiplier D s w
        let J := potential C t w
        (∀ x,‖N x‖≤1) ∧
        ∀ x v, ⟪v,hNPos J N x v⟫_ℝ ≤
          ⟪v,V0808InitialNativeHessian.matrix C t (x+t • w) v⟫_ℝ+
          (12*priceC C.q)^2*C.a*initialGram C.frame (prior C) (x,(D x).symm w) v v := by
  obtain ⟨D,hD,hS,hI,hN⟩ := V0808InitialNativeMultiplier.actual C ht
  refine ⟨D,hD,?_⟩
  intro s hs w N J
  obtain ⟨hSmooth,hContract,_⟩ := hN s hs w
  refine ⟨hContract,?_⟩
  intro x v
  have hDiff : DifferentiableAt ℝ N x := hSmooth.differentiable (by norm_num) _
  rw [V0808InitialNativeAugmentedHessian.form J N x v hDiff,
    V0808InitialNativeSideHeat.matrix C ht w x v v]
  refine add_le_add (le_refl _) ?_
  let H := initialGram C.frame (prior C) (x,(D x).symm w) v v
  have hP := V0808InitialNativeWeightedSide.derivative C ht D hD hS hI hs.1 x w v
    (std (I:=Fin d))
  have hH : 0≤H := init_nonneg C.hk C.pars.1 (C.hU.differentiable one_ne_zero)
    C.hsc C.hlip C.x₀ C.hmode C.frame _ _
  have hn : 0≤s*(1/16-s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have hScale : 256*s^2≤1 := by nlinarith only [hs.2,hn]
  exact hP.trans (by
    change 256*s^2*(12*priceC C.q)^2*C.a*H≤(12*priceC C.q)^2*C.a*H
    calc
      _ = (256*s^2)*((12*priceC C.q)^2*C.a*H) := by ring
      _ ≤ _ := mul_le_of_le_one_left
        (mul_nonneg (mul_nonneg (sq_nonneg _) C.pars.1.le) hH) hScale)

#print axioms actual
end
end ColdStartV13.V0808InitialNativeAugmentedPrice

#assert_standard_axioms ColdStartV13.V0808InitialNativeAugmentedPrice.actual

/-! At the same frozen physical root, the normalized side momentum
(r_β z_β) is charged by the written curvature plus the native
initial-Hessian bank. The factor is left literal for the subsequent
one-observation transport; no averaging or law replacement occurs. -/
namespace ColdStartV13.V0808InitialNativeWeightedRootPoint
open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.V0808InitialNativePrior (prior)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.V0808InitialNativeAugmentedHessian (hNRoot hNPos)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot_inner hessianRoot_adjoint)
open ColdStartV13.V0808InitialNativeSideHeat (potential)
open ColdStartV13.V0808InitialNativeMultiplier (multiplier)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    ∃ D : X→X≃X, (∀ x z,D x z=B C.frame t x z) ∧
      ∀ s∈Icc (0:ℝ) (1/16),∀ (w x z : X) (r : ℝ),
        let J := potential C t w
        let hJ := (V0808InitialNativeSideHeat.actual C ht w).1
        let N := multiplier D s w
        ‖hNRoot J hJ N x (r • z)‖^2 ≤
          r^2*(⟪z,V0808InitialNativeHessian.matrix C t (x+t • w) z⟫_ℝ+
          (12*priceC C.q)^2*C.a*initialGram C.frame (prior C) (x,(D x).symm w) z z) := by
  obtain ⟨D,hD,hBudget⟩ := V0808InitialNativeAugmentedPrice.actual C ht
  obtain ⟨E,hE,_,_,hSmooth⟩ := V0808InitialNativeMultiplier.actual C ht
  have he : E=D := funext fun x=>Equiv.ext fun z=>(hE x z).trans (hD x z).symm
  refine ⟨D,hD,?_⟩
  intro s hs w x z r J hJ N
  have hN : ContDiff ℝ 2 N := by
    change ContDiff ℝ 2 (multiplier D s w)
    rw [←he]
    exact (hSmooth s hs w).1
  have hND : DifferentiableAt ℝ N x := hN.differentiable (by norm_num) _
  have hPSD (y v : X) : 0≤fderiv ℝ (fderiv ℝ J) y v v :=
    (V0808InitialNativeSideHeat.curvature C ht w y v).1
  have hH := hessianRoot_inner J hJ hPSD x z z
  rw [hessianRoot_adjoint,real_inner_self_eq_norm_sq] at hH
  rw [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    V0808InitialNativeAugmentedHessian.square J hJ hPSD N x z hND,hH,
    ←V0808InitialNativeAugmentedHessian.form J N x z hND]
  exact mul_le_mul_of_nonneg_left ((hBudget s hs w).2 x z) (sq_nonneg r)

#print axioms actual
end
end ColdStartV13.V0808InitialNativeWeightedRootPoint


#assert_standard_axioms ColdStartV13.V0808InitialNativeWeightedRootPoint.actual
namespace ColdStartV13.V0808InitialNativeWeightedPhysicalPoint
export ColdStartV13.V0808InitialNativeWeightedSide (derivative)
export ColdStartV13.V0808InitialNativeWeightedRootPoint (actual)
end ColdStartV13.V0808InitialNativeWeightedPhysicalPoint

#assert_standard_axioms ColdStartV13.V0808InitialNativeWeightedPhysicalPoint.derivative
#assert_standard_axioms ColdStartV13.V0808InitialNativeWeightedPhysicalPoint.actual
