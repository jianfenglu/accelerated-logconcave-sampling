import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackInitialInverseOperator
import ColdStartV13.VisitStackInitialWeightConnector
import ColdStartV13.VisitInitialPhysicalCotangent
import ColdStartV13.ClockScheduledHstarPrice

/-! The inverse-transpose weighted bank's root insertion is the same
literal D_z inverse used by the physical continuous initial side read.
In particular the correction does not contain any auxiliary clock. -/
namespace ColdStartV13.V0808InitialNativeRootInverseIdentity
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitGrid ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitInitialPhysicalCotangent (initial_is_b)
open ColdStartV13.VisitInitialTrueMarkPrices (is_mark term)
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock)
open ColdStartV13.ImplicitRowBlockLift (includeBlock)
open ColdStartV13.VisitStackNativeInitialJoint (paddedCorrection)
open ColdStartV13.VisitStackInitialWeightConnector (block_isometry_adjoint)
open ColdStartV13.VisitInverseScoreBanks (score)
open ColdStartV13.ComparisonTableTree (rootRadius)
open ColdStartV13.VisitStackInitialInverseOperator (jointEquiv jointEquiv_apply score_joint_eq scheduled_initial_small)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => ColdStartV13.GaussianSobolev.V (Bool×Fin d)

theorem marked (C : Data d) (t : ℝ) (x z : X) :
    VisitInitialPhysicalMarks.read C.frame t false (twoBlock (x,z))=B C.frame t x z-z := by
  let T := ∑ i, primitiveWeight C.p C.p1 (2*t) i • C.frame.force (rootRadius C.p i) (C.frame.rootSolve x z i)
  have h := congrFun (is_mark C.frame C.p1 t false) (x,z)
  change -T=VisitInitialPhysicalMarks.read C.frame t false (twoBlock (x,z)) at h
  have hu := initial_is_b C.frame C.p1 t x z
  change z-T=B C.frame t x z at hu
  rw [←h,←hu]
  abel

theorem inverse_form (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (D : X→X≃X) (hD : ∀x z,D x z=B C.frame t x z)
    (hS : Differentiable ℝ (fun y : X×X=>D y.1 y.2))
    (hI : Differentiable ℝ (fun y : X×X=>(D y.1).symm y.2))
    (x w zβ : X) :
    let A := fderiv ℝ (paddedCorrection C.frame t)
    let Z := twoBlock (x,(D x).symm w)
    let I := includeBlock (ι:=Fin d) true
    I.adjoint (score A 1 Z (I zβ))=
      (fderiv ℝ (D x).symm w).adjoint zβ-zβ := by
  intro A Z I
  have hA : 90≤C.A := by have := C.hA; omega
  obtain ⟨hP,hAC,hsmall⟩ := scheduled_initial_small hA C.k16
    (show C.k=2^C.s from rfl) C.cut C.hk C.hU C.hsc C.hlip C.x₀ C.hmode ht
  let P := paddedCorrection C.frame t
  let z := (D x).symm w
  let J := jointEquiv A hAC hsmall Z
  let O := includeBlock (ι:=Fin d) false
  let G := fun y : W=>y+P y
  let Gx : X→W := fun a=>O x+I a
  have hG₀ (a : X) : Gx a=twoBlock (x,a) := rfl
  have hGx : G ∘ Gx=fun a=>O x+I (D x a) := by
    funext a
    have hM : P (Gx a)=I (D x a-a) := by
      rw [hG₀]
      exact congrArg (fun y : X=>I y) ((marked C t x a).trans (by rw [hD]))
    change Gx a+P (Gx a)=O x+I (D x a)
    rw [hM,map_sub]
    dsimp only [Gx]
    abel
  have hF : HasFDerivAt G (ContinuousLinearMap.id ℝ W+A Z) Z :=
    (hasFDerivAt_id _).add ((hP.differentiable_one Z).hasFDerivAt)
  have hIns : HasFDerivAt Gx I z := I.hasFDerivAt.const_add (O x)
  have hin : Differentiable ℝ (fun u : X=>(x,u)) :=
    fun u=>(hasFDerivAt_prodMk_right (𝕜:=ℝ) x u).differentiableAt
  have hB : Differentiable ℝ (D x) := hS.comp hin
  have hBi : Differentiable ℝ (D x).symm := hI.comp hin
  have eG : Gx z=Z := hG₀ z
  have hFGx : HasFDerivAt G (ContinuousLinearMap.id ℝ W+A Z) (Gx z) := by
    rw [eG]
    exact hF
  have hLeft := (hFGx.comp z hIns).fderiv
  rw [hGx] at hLeft
  have hRight := ((I.hasFDerivAt.comp z (hB z).hasFDerivAt).const_add (O x)).fderiv
  have hLink : (ContinuousLinearMap.id ℝ W+A Z).comp I=I.comp (fderiv ℝ (D x) z) :=
    hLeft.symm.trans hRight
  have hJ (v : X) : J (I v)=I (fderiv ℝ (D x) z v) := by
    exact (jointEquiv_apply A hAC hsmall Z (I v)).trans (DFunLike.congr_fun hLink v)
  let K := fderiv ℝ (D x).symm w
  have hDinv := (VisitChartDivergence.pointwise_inverse (D x) hB hBi z).1
  have hPoint : D x z=w := (D x).apply_symm_apply w
  rw [hPoint] at hDinv
  have hJM : J.symm.toContinuousLinearMap.comp I=I.comp K := by
    apply ContinuousLinearMap.ext
    intro v
    change J.symm (I v)=I (K v)
    apply J.injective
    rw [ContinuousLinearEquiv.apply_symm_apply,hJ]
    exact congrArg (fun y : X=>I y) (DFunLike.congr_fun hDinv v).symm
  have hAdj := congrArg (fun K : X→L[ℝ] W=>K.adjoint) hJM
  rw [adjoint_comp,adjoint_comp] at hAdj
  have hZ := DFunLike.congr_fun hAdj (I zβ)
  change I.adjoint (J.symm.toContinuousLinearMap.adjoint (I zβ))=K.adjoint (I.adjoint (I zβ)) at hZ
  have hIz : I.adjoint (I zβ)=zβ := block_isometry_adjoint true zβ
  rw [hIz] at hZ
  rw [score_joint_eq A hAC hsmall Z (I zβ),map_sub,hZ,hIz]

#print axioms marked
#print axioms inverse_form
end
end ColdStartV13.V0808InitialNativeRootInverseIdentity

#assert_standard_axioms ColdStartV13.V0808InitialNativeRootInverseIdentity.inverse_form
