import ColdStartV13.VisitGramGeometry
import ColdStartV13.SpectralEntropy
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Operator-valued square-root Klein inequality in the finite spectral model. -/

namespace ColdStartV13.VisitMatrixKlein

open Finset Real InnerProductSpace ContinuousLinearMap
open VisitGramGeometry
open scoped RealInnerProductSpace

noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype I]

def overlap (u v : OrthonormalBasis I ℝ E) (i j : I) : ℝ := ⟪u i,v j⟫^2

omit [FiniteDimensional ℝ E] in
theorem overlap_row (u v : OrthonormalBasis I ℝ E) (i : I) : ∑ j, overlap u v i j = 1 := by
  unfold overlap
  rw [v.sum_sq_inner_left,u.orthonormal.norm_eq_one,one_pow]

omit [FiniteDimensional ℝ E] in
theorem overlap_column (u v : OrthonormalBasis I ℝ E) (j : I) : ∑ i, overlap u v i j = 1 := by
  unfold overlap
  rw [u.sum_sq_inner_right,v.orthonormal.norm_eq_one,one_pow]

private theorem left_eigen (P : E →L[ℝ] E) (hP : P.adjoint = P) {a : ℝ} {x y : E}
    (hx : P x = a • x) :
    ⟪x,P y⟫ = a*⟪x,y⟫ := by
  rw [← P.adjoint_inner_left,hP,hx,real_inner_smul_left]

theorem hs_two_spectra (u v : OrthonormalBasis I ℝ E)
    (A B : E →L[ℝ] E) (hA : A.adjoint = A) (a b : I → ℝ)
    (ha : ∀ i, A (u i) = a i • u i) (hb : ∀ j, B (v j) = b j • v j) :
    hsSq v (A-B) = ∑ i, ∑ j, overlap u v i j*(a i-b j)^2 := by
  unfold hsSq
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← u.sum_sq_inner_right]
  apply sum_congr rfl
  intro i _
  rw [sub_apply,inner_sub_right,left_eigen A hA (ha i),hb,real_inner_smul_right,overlap]
  ring

private theorem centered_quadratic (u v : OrthonormalBasis I ℝ E)
    (A B : E →L[ℝ] E) (hA : A.adjoint = A) (a b : I → ℝ)
    (ha : ∀ i, A (u i) = a i • u i) (hb : ∀ j, B (v j) = b j • v j) (j : I) :
    ⟪v j,(A-B) (v j)⟫ = ∑ i, overlap u v i j*(a i-b j) := by
  rw [← u.sum_inner_mul_inner (v j) ((A-B) (v j))]
  apply sum_congr rfl
  intro i _
  rw [sub_apply,inner_sub_right,left_eigen A hA (ha i),hb,real_inner_smul_right,
    overlap]
  simp_rw [real_inner_comm (v j) (u i)]
  ring

theorem tangent_two_spectra (u v : OrthonormalBasis I ℝ E)
    (A B : E →L[ℝ] E) (hA : A.adjoint = A) (a b : I → ℝ)
    (ha : ∀ i, A (u i) = a i • u i) (hb : ∀ j, B (v j) = b j • v j) (c : I → ℝ) :
    (∑ j, c j*⟪v j,(A-B) (v j)⟫) =
      ∑ i, ∑ j, overlap u v i j*(c j*(a i-b j)) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [centered_quadratic u v A B hA a b ha hb j,mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- The square-root inequality is for actual linear maps with the
indicated diagonalizations. Only the lower comparison spectrum must
be strictly positive; the upper projection may include zero modes. -/
theorem operator_klein (u v : OrthonormalBasis I ℝ E)
    (A B As Bs : E →L[ℝ] E) (hA : A.adjoint = A) (hAs : As.adjoint = As)
    (a b : I → ℝ) (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ j, 0 < b j)
    (ha : ∀ i, A (u i) = a i • u i) (hb : ∀ j, B (v j) = b j • v j)
    (has : ∀ i, As (u i) = √(a i) • u i) (hbs : ∀ j, Bs (v j) = √(b j) • v j) :
    hsSq v (As-Bs) ≤
      (∑ i, a i*log (a i))-(∑ j, b j*log (b j))-
        ∑ j, (1+log (b j))*⟪v j,(A-B) (v j)⟫ := by
  rw [hs_two_spectra u v As Bs hAs _ _ has hbs,tangent_two_spectra u v A B hA a b ha hb]
  exact ColdStartV13.SpectralEntropy.klein_spectral a b (overlap u v) ha₀ hb₀
    (fun _ _ => sq_nonneg _) (overlap_row u v) (overlap_column u v)

section SpectralFunctions

private def diagLinear (u : OrthonormalBasis I ℝ E) (a : I → ℝ) : E →ₗ[ℝ] E where
  toFun x := ∑ i, (a i*⟪u i,x⟫) • u i
  map_add' x y := by simp [inner_add_right,mul_add,add_smul,sum_add_distrib]
  map_smul' c x := by
    simp only [real_inner_smul_right,RingHom.id_apply]
    rw [Finset.smul_sum]
    apply sum_congr rfl
    intro j _
    rw [smul_smul]
    congr 1
    ring

def spectralDiagonal (u : OrthonormalBasis I ℝ E) (a : I → ℝ) : E →L[ℝ] E :=
  (diagLinear u a).toContinuousLinearMap

theorem diagonal_eigen (u : OrthonormalBasis I ℝ E) (a : I → ℝ) (j : I) :
    spectralDiagonal u a (u j) = a j • u j := by
  classical
  change ∑ i, (a i*⟪u i,u j⟫) • u i = _
  simp [orthonormal_iff_ite.mp u.orthonormal,mul_ite,ite_smul]

theorem diagonal_adjoint (u : OrthonormalBasis I ℝ E) (a : I → ℝ) :
    (spectralDiagonal u a).adjoint = spectralDiagonal u a := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  change ⟪∑ i, (a i*⟪u i,x⟫) • u i,y⟫ = ⟪x,∑ i, (a i*⟪u i,y⟫) • u i⟫
  simp_rw [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  apply sum_congr rfl
  intro i _
  rw [real_inner_comm x (u i)]
  ring

def spectralRoot (A : E →L[ℝ] E) (hA : A.IsSymmetric) : E →L[ℝ] E :=
  spectralDiagonal (hA.eigenvectorBasis rfl) (fun i => √(hA.eigenvalues rfl i))

theorem spectralRoot_eigen (A : E →L[ℝ] E) (hA : A.IsSymmetric) (i : Fin (Module.finrank ℝ E)) :
    spectralRoot A hA (hA.eigenvectorBasis rfl i) =
      √(hA.eigenvalues rfl i) • hA.eigenvectorBasis rfl i :=
  diagonal_eigen _ _ i

theorem spectralRoot_adjoint (A : E →L[ℝ] E) (hA : A.IsSymmetric) :
    (spectralRoot A hA).adjoint = spectralRoot A hA :=
  diagonal_adjoint _ _

def matrixEntropy (A : E →L[ℝ] E) (hA : A.IsSymmetric) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), hA.eigenvalues rfl i*log (hA.eigenvalues rfl i)

theorem spectralRoot_klein (A B : E →L[ℝ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hAn : ∀ x, 0 ≤ ⟪x,A x⟫) (hBp : ∀ x ≠ 0, 0 < ⟪x,B x⟫) :
    let b := hB.eigenvectorBasis rfl
    hsSq b (spectralRoot A hA-spectralRoot B hB) ≤
      matrixEntropy A hA-matrixEntropy B hB-
      ∑ j, (1+log (hB.eigenvalues rfl j))*⟪b j,(A-B) (b j)⟫ := by
  dsimp only [matrixEntropy]
  let u := hA.eigenvectorBasis rfl
  let v := hB.eigenvectorBasis rfl
  have heA : ∀ i, A (u i) = hA.eigenvalues rfl i • u i := hA.apply_eigenvectorBasis rfl
  have heB : ∀ j, B (v j) = hB.eigenvalues rfl j • v j := hB.apply_eigenvectorBasis rfl
  have ha (i : Fin (Module.finrank ℝ E)) : 0 ≤ hA.eigenvalues rfl i := by
    have hh := hAn (u i)
    rw [heA,real_inner_smul_right,real_inner_self_eq_norm_sq,u.orthonormal.norm_eq_one,
      one_pow,mul_one] at hh
    exact hh
  have hb (j : Fin (Module.finrank ℝ E)) : 0 < hB.eigenvalues rfl j := by
    have hh := hBp (v j) (v.orthonormal.ne_zero j)
    rw [heB,real_inner_smul_right,real_inner_self_eq_norm_sq,v.orthonormal.norm_eq_one,
      one_pow,mul_one] at hh
    exact hh
  exact operator_klein u v A B _ _ hA.clm_adjoint_eq (spectralRoot_adjoint _ hA)
    _ _ ha hb heA heB (spectralRoot_eigen _ hA) (spectralRoot_eigen _ hB)

theorem spectralRoot_square (A : E →L[ℝ] E) (hA : A.IsSymmetric)
    (hAn : ∀ x, 0 ≤ ⟪x,A x⟫) :
    (spectralRoot A hA).comp (spectralRoot A hA) = A := by
  let u := hA.eigenvectorBasis rfl
  have he : ∀ i, A (u i) = hA.eigenvalues rfl i • u i := hA.apply_eigenvectorBasis rfl
  have hN (i : Fin (Module.finrank ℝ E)) : 0 ≤ hA.eigenvalues rfl i := by
    have h := hAn (u i)
    rwa [he,real_inner_smul_right,real_inner_self_eq_norm_sq,u.orthonormal.norm_eq_one,
      one_pow,mul_one] at h
  have hb (i : Fin (Module.finrank ℝ E)) :
      ((spectralRoot A hA).comp (spectralRoot A hA)) (u i) = A (u i) := by
    rw [comp_apply,show spectralRoot A hA (u i) = _ from spectralRoot_eigen A hA i,
      map_smul,show spectralRoot A hA (u i) = _ from spectralRoot_eigen A hA i,
      smul_smul,← pow_two,Real.sq_sqrt (hN i),he]
  ext x
  rw [← u.sum_repr x]
  simp only [map_sum,map_smul,hb]

end SpectralFunctions

end
end ColdStartV13.VisitMatrixKlein
