import ColdStartV13.VisitSpectralContinuity
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Differentiating the actual positive-definite matrix square root
The derivative is the inverse of the true Sylvester operator at the
positive root. This uses the quadratic remainder identity rather than
differentiating eigenvectors.
-/
namespace ColdStartV13.VisitRootDerivative

open Finset Real InnerProductSpace ContinuousLinearMap Filter Asymptotics
open ColdStartV13.VisitMatrixKlein ColdStartV13.VisitSpectralContinuity
open scoped RealInnerProductSpace Topology
noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype I]
local notation "EndOf" E:max => (E →L[ℝ] E)

def sylvester (R : EndOf E) : (EndOf E) →L[ℝ] (EndOf E) :=
  (ContinuousLinearMap.mul ℝ (EndOf E)) R+(ContinuousLinearMap.mul ℝ (EndOf E)).flip R

omit [FiniteDimensional ℝ E] in
theorem sylvester_apply (R X : EndOf E) : sylvester R X = R*X+X*R := rfl

theorem sylvester_injective (R : EndOf E) (hR : R.adjoint = R)
    (u : OrthonormalBasis I ℝ E) (ell : I → ℝ)
    (hell : ∀ i, 0 < ell i) (hRu : ∀ i, R (u i) = (ell i) • u i) :
    Function.Injective (sylvester R) := by
  have hKer (X : EndOf E) (hX : sylvester R X = 0) : X = 0 := by
    have hEntry (i j : I) : ⟪u i,X (u j)⟫ = 0 := by
      have hz := congrArg (fun Z : EndOf E => ⟪u i,Z (u j)⟫) hX
      simp only [sylvester_apply,add_apply,inner_add_right,zero_apply,inner_zero_right] at hz
      change ⟪u i,R (X (u j))⟫+⟪u i,X (R (u j))⟫ = 0 at hz
      have hR' : ⟪u i,R (X (u j))⟫ = (ell i)*⟪u i,X (u j)⟫ := by
        rw [←R.adjoint_inner_left,hR,hRu,real_inner_smul_left]
      rw [hR',hRu,map_smul,real_inner_smul_right] at hz
      rw [←add_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left (add_pos (hell i) (hell j)).ne'
    have hBasis (j : I) : X (u j) = 0 := by
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [← u.sum_sq_inner_right,show (∑ i, ⟪u i,X (u j)⟫^2) = 0 by simp [hEntry]]
    ext x
    rw [←u.sum_repr x]
    simp [map_sum,map_smul,hBasis]
  intro X Y h
  apply sub_eq_zero.mp
  exact hKer _ (by rw [map_sub,h,sub_self])

/-- Exact inverse of the Sylvester map on all endomorphisms, not just
the symmetric tangent space. -/
def sylvesterEquiv (R : EndOf E) (hR : R.adjoint = R)
    (u : OrthonormalBasis I ℝ E) (ell : I → ℝ)
    (hell : ∀ i, 0 < ell i) (hRu : ∀ i, R (u i) = (ell i) • u i) :
    (EndOf E) ≃L[ℝ] (EndOf E) :=
  (LinearEquiv.ofInjectiveEndo (sylvester R).toLinearMap
    (sylvester_injective R hR u ell hell hRu)).toContinuousLinearEquiv

theorem sylvesterEquiv_apply (R : EndOf E) (hR : R.adjoint = R)
    (u : OrthonormalBasis I ℝ E) (ell : I → ℝ)
    (hell : ∀ i, 0 < ell i) (hRu : ∀ i, R (u i) = (ell i) • u i) (X : EndOf E) :
    sylvesterEquiv R hR u ell hell hRu X = R*X+X*R := rfl

omit [FiniteDimensional ℝ E] in
theorem square_increment (R X : EndOf E) :
    (R+X)*(R+X)-R*R = sylvester R X+X*X := by
  rw [sylvester_apply]
  noncomm_ring

/-- Exact inverse specialized to the canonical positive spectral root. -/
def rootSylvester (B : EndOf E) (hB : B.IsSymmetric) {η : ℝ} (hη : 0 < η)
    (hBg : ∀ x, η*‖x‖^2 ≤ ⟪x,B x⟫) : (EndOf E) ≃L[ℝ] (EndOf E) :=
  sylvesterEquiv (spectralRoot B hB) (spectralRoot_adjoint B hB) (hB.eigenvectorBasis rfl)
    (fun i => √(hB.eigenvalues rfl i))
    (fun i => sqrt_pos.mpr (hη.trans_le (eigen_lower_of_form B hB η hBg i)))
    (spectralRoot_eigen B hB)

theorem rootSylvester_apply (B : EndOf E) (hB : B.IsSymmetric) {η : ℝ} (hη : 0 < η)
    (hBg : ∀ x, η*‖x‖^2 ≤ ⟪x,B x⟫) (X : EndOf E) :
    rootSylvester B hB hη hBg X = sylvester (spectralRoot B hB) X := rfl

theorem root_increment_exact (A B : EndOf E) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hAn : ∀ x, 0 ≤ ⟪x,A x⟫) {η : ℝ} (hη : 0 < η)
    (hBg : ∀ x, η*‖x‖^2 ≤ ⟪x,B x⟫) :
    let S := (rootSylvester B hB hη hBg).symm
    let Δ := spectralRoot A hA-spectralRoot B hB
    Δ-S (A-B) = -(S (Δ*Δ)) := by
  dsimp only
  let Δ := spectralRoot A hA - spectralRoot B hB
  let R := spectralRoot B hB
  let T := rootSylvester B hB hη hBg
  let S := T.symm
  have hBn : ∀ x, 0 ≤ ⟪x,B x⟫ :=
    fun x => (mul_nonneg hη.le (sq_nonneg _) : 0 ≤ η*‖x‖^2).trans (hBg x)
  have hAr : R+Δ = spectralRoot A hA := by dsimp [R,Δ]; abel
  have hBsq : R*R = B := spectralRoot_square B hB hBn
  have hAsq : (R+Δ)*(R+Δ) = A := by
    rw [hAr]; exact spectralRoot_square A hA hAn
  have hEq : A-B = T Δ + Δ*Δ := by
    rw [rootSylvester_apply]
    change A-B = sylvester R Δ+Δ*Δ
    rw [←square_increment,hAsq,hBsq]
  change Δ-S (A-B) = -(S (Δ*Δ))
  rw [hEq,map_add,show S (T Δ) = Δ from T.symm_apply_apply Δ]
  abel

theorem root_quadratic_remainder (A B : EndOf E) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hAn : ∀ x, 0 ≤ ⟪x,A x⟫) {η : ℝ} (hη : 0 < η)
    (hBg : ∀ x, η*‖x‖^2 ≤ ⟪x,B x⟫) :
    let S := ((rootSylvester B hB hη hBg).symm : (EndOf E) →L[ℝ] (EndOf E))
    let C := (√η)⁻¹*√(Module.finrank ℝ E:ℝ)
    ‖spectralRoot A hA-spectralRoot B hB-S (A-B)‖ ≤ ‖S‖ * C^2 * ‖A-B‖^2 := by
  dsimp only
  let S := ((rootSylvester B hB hη hBg).symm : (EndOf E) →L[ℝ] (EndOf E))
  let C := (√η)⁻¹*√(Module.finrank ℝ E:ℝ)
  let Δ := spectralRoot A hA-spectralRoot B hB
  have hZ := root_increment_exact A B hA hB hAn hη hBg
  change Δ-S (A-B) = -(S (Δ*Δ)) at hZ
  rw [hZ,norm_neg]
  have hDelta : ‖Δ‖ ≤ C * ‖A-B‖ := op_spectral_root_gap A B hA hB hη hAn hBg
  calc
    _ ≤ ‖S‖ * ‖Δ * Δ‖ := S.le_opNorm _
    _ ≤ ‖S‖ * ‖Δ‖^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg S)
    _ ≤ ‖S‖ * (C * ‖A-B‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hDelta 2) (norm_nonneg S)
    _ = _ := by rw [mul_pow,mul_assoc]

omit [FiniteDimensional ℝ E] in
theorem gap_stable (A B : EndOf E) {η : ℝ}
    (hBg : ∀ x, η*‖x‖^2 ≤ ⟪x,B x⟫) (hAB : ‖A-B‖ ≤ η) :
    ∀ x, 0 ≤ ⟪x,A x⟫ := by
  intro x
  have hP : |⟪x,(A-B) x⟫| ≤ η*‖x‖^2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hOp := (A-B).le_opNorm x
    have h2 := mul_le_mul_of_nonneg_right hAB (norm_nonneg x)
    have h3 := mul_le_mul_of_nonneg_left (hOp.trans h2) (norm_nonneg x)
    simpa only [pow_two,mul_left_comm,mul_comm,mul_assoc] using h3
  rw [sub_apply,inner_sub_right] at hP
  linarith [(abs_le.mp hP).1,hBg x]

section Parameter
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A true derivative through an arbitrary symmetric matrix-valued
family. The positive gap is needed only at the basepoint. -/
theorem root_family_hasFDerivAt
    (A : V → EndOf E) (hA : ∀ v, (A v).IsSymmetric)
    (A' : V →L[ℝ] (EndOf E)) (z : V) (hD : HasFDerivAt A A' z)
    {η : ℝ} (hη : 0 < η) (hBg : ∀ x, η*‖x‖^2 ≤ ⟪x,A z x⟫) :
    HasFDerivAt (fun v => spectralRoot (A v) (hA v))
      ((((rootSylvester (A z) (hA z) hη hBg).symm : (EndOf E) →L[ℝ] (EndOf E))).comp A') z := by
  let S := ((rootSylvester (A z) (hA z) hη hBg).symm : (EndOf E) →L[ℝ] (EndOf E))
  let C := (√η)⁻¹*√(Module.finrank ℝ E:ℝ)
  let R := fun v => spectralRoot (A v) (hA v)
  let rem := fun v => R v-R z-S (A v-A z)
  obtain ⟨K,hK,hO⟩ := hD.isBigO_sub.exists_nonneg
  have hPos : ∀ᶠ v in 𝓝 z, ∀ x, 0 ≤ ⟪x,A v x⟫ := by
    have hc := ((hD.continuousAt.sub continuousAt_const).norm).eventually_lt continuousAt_const
      (show ‖A z-A z‖ < η by simpa using hη)
    exact hc.mono (fun v hv => gap_stable (A v) (A z) hBg hv.le)
  have hRem : rem =o[𝓝 z] fun v => v-z := by
    apply Asymptotics.IsLittleO.of_bound
    intro a ha
    let D := ‖S‖*C^2*K^2
    have hD₀ : 0 ≤ D := by dsimp [D]; positivity
    have hr : 0 < a/(D+1) := by positivity
    have hBall' : ∀ᶠ v in 𝓝 z, v ∈ Metric.ball z (a/(D+1)) := Metric.ball_mem_nhds z hr
    have hBall : ∀ᶠ v in 𝓝 z, ‖v-z‖ < a/(D+1) :=
      hBall'.mono (fun _ hx => by simpa only [Metric.mem_ball,dist_eq_norm] using hx)
    filter_upwards [hBall,hPos,hO.bound] with v hv hPv hKv
    have hBase := root_quadratic_remainder (A v) (A z) (hA v) (hA z) hPv hη hBg
    change ‖rem v‖ ≤ ‖S‖*C^2 * ‖A v-A z‖^2 at hBase
    have hSq := pow_le_pow_left₀ (norm_nonneg (A v-A z)) hKv 2
    have hMult : D*‖v-z‖ ≤ a := by
      have ht := (lt_div_iff₀ (by positivity : 0 < D+1)).mp hv
      nlinarith [norm_nonneg (v-z)]
    calc
      _ ≤ ‖S‖*C^2 * ‖A v-A z‖^2 := hBase
      _ ≤ ‖S‖*C^2*(K*‖v-z‖)^2 :=
        mul_le_mul_of_nonneg_left hSq (by positivity)
      _ = (D*‖v-z‖)*‖v-z‖ := by dsimp [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hMult (norm_nonneg _)
  have hLS : HasFDerivAt (fun v => S (A v)) (S.comp A') z := S.hasFDerivAt.comp z hD
  rw [hasFDerivAt_iff_isLittleO]
  refine (hRem.add hLS.isLittleO).congr (fun v => ?_) (fun _ => rfl)
  dsimp only [rem,R,Pi.add_apply]
  rw [map_sub]
  abel

def symmetricPart : (EndOf E) →L[ℝ] (EndOf E) :=
  (1/2:ℝ) • (ContinuousLinearMap.id ℝ _ +
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap)

theorem symmetricPart_apply (A : EndOf E) : symmetricPart A = (1/2:ℝ) • (A+A.adjoint) := rfl

theorem symmetricPart_symmetric (A : EndOf E) : (symmetricPart A).IsSymmetric := by
  rw [symmetricPart_apply]
  intro x y
  change ⟪(1/2:ℝ) • (A x+A.adjoint x),y⟫ = ⟪x,(1/2:ℝ) • (A y+A.adjoint y)⟫
  rw [real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
    A.adjoint_inner_left,A.adjoint_inner_right,add_comm]
 
theorem symmetricPart_eq (A : EndOf E) (hA : A.IsSymmetric) : symmetricPart A = A := by
  rw [symmetricPart_apply,hA.clm_adjoint_eq,←two_smul ℝ A,smul_smul]
  norm_num

/-- Canonical extension to all real matrices, used so the nonlinear
OU composition lives in full Frobenius coordinates. It agrees with the
canonical spectral root on every symmetric input. -/
def fullRoot (A : EndOf E) : EndOf E :=
  spectralRoot (symmetricPart A) (symmetricPart_symmetric A)

theorem fullRoot_of_symmetric (A : EndOf E) (hA : A.IsSymmetric) :
    fullRoot A = spectralRoot A hA := by
  have hMove (D : EndOf E) (hD : D.IsSymmetric) (e : D = A) :
      spectralRoot D hD = spectralRoot A hA := by subst D; rfl
  exact hMove _ _ (symmetricPart_eq A hA)

theorem fullRoot_hasFDerivAt (B : EndOf E) (hB : B.IsSymmetric)
    {η : ℝ} (hη : 0 < η) (hBg : ∀ x, η*‖x‖^2 ≤ ⟪x,B x⟫) :
    HasFDerivAt fullRoot
      ((((rootSylvester B hB hη hBg).symm : (EndOf E) →L[ℝ] (EndOf E))).comp symmetricPart) B := by
  have hBg' : ∀ x, η*‖x‖^2 ≤ ⟪x,symmetricPart B x⟫ := by
    simpa only [symmetricPart_eq B hB] using hBg
  have hD : HasFDerivAt (fun A : EndOf E => symmetricPart A) symmetricPart B :=
    (symmetricPart (E := E)).hasFDerivAt
  have hh := root_family_hasFDerivAt (fun A : EndOf E => symmetricPart A) symmetricPart_symmetric
    symmetricPart B hD hη hBg'
  have hMove (A : EndOf E) (hA : A.IsSymmetric) (hAg : ∀ x, η*‖x‖^2 ≤ ⟪x,A x⟫)
      (eq : A = B) : rootSylvester A hA hη hAg = rootSylvester B hB hη hBg := by
    subst A
    rfl
  change HasFDerivAt fullRoot
    ((((rootSylvester (symmetricPart B) (symmetricPart_symmetric B) hη hBg').symm :
       (EndOf E) →L[ℝ] (EndOf E))).comp symmetricPart) B at hh
  rw [hMove _ _ _ (symmetricPart_eq B hB)] at hh
  exact hh

end Parameter

end
end ColdStartV13.VisitRootDerivative
