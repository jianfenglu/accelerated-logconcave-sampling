import ColdStartV13.GaussianSobolevGrowth

/-! Exact skew cancellation for the calibrated gain adjoint. Center
coordinates can be present in the smooth source, but are not summed
over by the divergence or by a Gaussian correction vector. -/

open Set Finset Filter
open scoped Topology
open ColdStartV13.GaussianSobolev

namespace ColdStartV13.SignedAngularSkewRule

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Gaussian adjoint with only the designated noise coordinates. -/
def noiseDiv (I : Finset ι) (U : ι → V ι → ℝ) (z : V ι) : ℝ :=
  ∑ i ∈ I, adjoint i (U i) z

theorem partial_prod {f g : V ι → ℝ} {z : V ι}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : ι) :
    partialD i (fun p => f p*g p) z = partialD i f z*g z + f z*partialD i g z := by
  have hd := hf.hasFDerivAt.mul hg.hasFDerivAt
  unfold partialD
  change fderiv ℝ (f*g) z (basisDir i) = _
  rw [hd.fderiv]
  simp only [add_apply, smul_apply,smul_eq_mul]
  ring

theorem noiseDiv_product (I : Finset ι) (U : ι → V ι → ℝ)
    (f : V ι → ℝ) (z : V ι) (hU : ∀ i ∈ I, DifferentiableAt ℝ (U i) z)
    (hf : DifferentiableAt ℝ f z) :
    noiseDiv I U z*f z =
      noiseDiv I (fun i p => U i p*f p) z + ∑ i ∈ I, U i z*partialD i f z := by
  unfold noiseDiv
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl (fun i hi => ?_)
  unfold adjoint
  rw [partial_prod (hU i hi) hf]
  ring

theorem noiseDiv_sum {σ : Type*} (I : Finset ι) (J : Finset σ)
    (U : σ → ι → V ι → ℝ) (z : V ι)
    (hU : ∀ j ∈ J, ∀ i ∈ I, DifferentiableAt ℝ (U j i) z) :
    noiseDiv I (fun i p => ∑ j ∈ J, U j i p) z = ∑ j ∈ J, noiseDiv I (U j) z := by
  unfold noiseDiv
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have he := HasFDerivAt.fun_sum (u:=J) (fun j hj => (hU j hj i hi).hasFDerivAt)
  have hd : partialD i (fun p => ∑ j ∈ J, U j i p) z =
      ∑ j ∈ J, partialD i (U j i) z := by
    simpa only [partialD,_root_.sum_apply] using
      congrArg (fun L : V ι →L[ℝ] ℝ => L (basisDir i)) he.fderiv
  simp only [adjoint,hd,mul_sum,sum_sub_distrib]

theorem mixed_symm {f : V ι → ℝ} {z : V ι} (hf : ContDiffAt ℝ 2 f z) (i j : ι) :
    partialD i (partialD j f) z = partialD j (partialD i f) z := by
  have hd (a b : ι) :
      partialD a (partialD b f) z = fderiv ℝ (fderiv ℝ f) z (basisDir a) (basisDir b) := by
    let L := ContinuousLinearMap.apply ℝ ℝ (basisDir b)
    have hh := L.hasFDerivAt.comp z ((hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    change fderiv ℝ (L ∘ fderiv ℝ f) z (basisDir a) = _
    rw [hh.fderiv]
    rfl
  rw [hd i j, hd j i]
  exact (hf.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 2)).eq _ _

/-- Hessian symmetry kills all of the product-rule remainder at the
evaluation point, even for a seed-dependent skew tensor. This is
the Appendix A rule `(DP)δ_Z S = δ_Z((DP)S)` on the active block. -/
theorem noiseDiv_skew_pullback (I : Finset ι)
    (S : ι → ι → V ι → ℝ) (P : V ι → ℝ) (z : V ι)
    (hP : ContDiffAt ℝ 2 P z)
    (hS : ∀ j ∈ I, ∀ i ∈ I, DifferentiableAt ℝ (S j i) z)
    (hSkew : ∀ j ∈ I, ∀ i ∈ I, S j i z = -(S i j z)) :
    noiseDiv I (fun i p => ∑ j ∈ I, partialD j P p * S j i p) z =
      ∑ j ∈ I, partialD j P z * noiseDiv I (S j) z := by
  have hDP (j : ι) : DifferentiableAt ℝ (partialD j P) z := by
    let L := ContinuousLinearMap.apply ℝ ℝ (basisDir j)
    exact L.differentiableAt.comp z
      ((hP.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero)
  rw [noiseDiv_sum I I (fun j i p => partialD j P p * S j i p) z
    (fun j hj i hi => (hDP j).mul (hS j hj i hi))]
  have hc : (∑ j ∈ I, ∑ i ∈ I, S j i z * partialD i (partialD j P) z) = 0 := by
    let C := fun j i => S j i z * partialD i (partialD j P) z
    have hC : ∀ j ∈ I, ∀ i ∈ I, C j i = -C i j := by
      intro j hj i hi
      dsimp [C]
      rw [hSkew j hj i hi,mixed_symm hP i j,neg_mul]
    change (∑ j ∈ I, ∑ i ∈ I, C j i) = 0
    have hNeg : (∑ j ∈ I, ∑ i ∈ I, C j i) = -(∑ j ∈ I, ∑ i ∈ I, C j i) := by
      calc
        _ = ∑ j ∈ I, ∑ i ∈ I, -C i j :=
          sum_congr rfl fun j hj => sum_congr rfl fun i hi => hC j hj i hi
        _ = -(∑ j ∈ I, ∑ i ∈ I, C i j) := by simp only [sum_neg_distrib]
        _ = _ := congrArg Neg.neg (sum_comm (s:=I) (t:=I))
    linarith
  have he (j : ι) (hj : j ∈ I) :
      noiseDiv I (fun i p => partialD j P p * S j i p) z =
        partialD j P z * noiseDiv I (S j) z - ∑ i ∈ I, S j i z * partialD i (partialD j P) z := by
    have h := noiseDiv_product I (S j) (partialD j P) z (hS j hj) (hDP j)
    rw [show (fun i p => partialD j P p * S j i p) =
      (fun i p => S j i p * partialD j P p) from by
        funext i p; exact mul_comm _ _]
    linarith
  rw [sum_congr rfl he,sum_sub_distrib,hc,sub_zero]

section Vector

variable {κ : Type*} [Fintype κ]

/-- A vector-valued adjoint over the same noise slots. -/
def vectorDiv (I : Finset ι) (U : ι → V ι → V κ) (z : V ι) : V κ :=
  ∑ i ∈ I, (z i • U i z - fderiv ℝ (U i) z (basisDir i))

/-- Embed a skew noise column in the full seed space, padding every
nondriven coordinate (in particular the external center) by zero. -/
def skewCol (I : Finset ι) (S : ι → ι → V ι → ℝ) (i : ι) (z : V ι) : V ι :=
  ∑ j ∈ I, S j i z • basisDir j

theorem vectorDiv_coord (I : Finset ι) (U : ι → V ι → V κ)
    (z : V ι) (hU : ∀ i ∈ I, DifferentiableAt ℝ (U i) z) (k : κ) :
    vectorDiv I U z k = noiseDiv I (fun i p => U i p k) z := by
  let L : V κ →L[ℝ] ℝ := EuclideanSpace.proj k
  change L (vectorDiv I U z) = _
  unfold vectorDiv noiseDiv
  rw [map_sum]
  apply sum_congr rfl
  intro i hi
  have hd := L.hasFDerivAt.comp z (hU i hi).hasFDerivAt
  change HasFDerivAt (fun p => U i p k) _ z at hd
  rw [adjoint,partialD,hd.fderiv,map_sub,map_smul]
  rfl

theorem skewCol_differentiable (I : Finset ι) (S : ι → ι → V ι → ℝ) (z : V ι)
    {i : ι} (hS : ∀ j ∈ I, DifferentiableAt ℝ (S j i) z) :
    DifferentiableAt ℝ (skewCol I S i) z := by
  exact DifferentiableAt.fun_sum (fun j hj => (hS j hj).smul_const (basisDir j))

/-- Vector-valued Gaussian divergence skew rule on the original
seed space. No derivatives in the center coordinates occur on the
right, even though the flow and skew coefficients may depend on them. -/
theorem vectorDiv_skew_pullback (I : Finset ι)
    (S : ι → ι → V ι → ℝ) (P : V ι → V κ) (z : V ι)
    (hP : ContDiffAt ℝ 2 P z)
    (hS : ∀ j ∈ I, ∀ i ∈ I, DifferentiableAt ℝ (S j i) z)
    (hSkew : ∀ j ∈ I, ∀ i ∈ I, S j i z = -(S i j z)) :
    vectorDiv I (fun i p => fderiv ℝ P p (skewCol I S i p)) z =
      fderiv ℝ P z (∑ j ∈ I, noiseDiv I (S j) z • basisDir j) := by
  have hU (i : ι) (hi : i ∈ I) :
      DifferentiableAt ℝ (fun p => fderiv ℝ P p (skewCol I S i p)) z :=
    ((hP.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (skewCol_differentiable I S z (fun j hj => hS j hj i hi))
  apply PiLp.ext
  intro k
  let L : V κ →L[ℝ] ℝ := EuclideanSpace.proj k
  let f := fun p => P p k
  have hF : ContDiffAt ℝ 2 f z := L.contDiff.contDiffAt.comp z hP
  have hnear : ∀ᶠ p in 𝓝 z, DifferentiableAt ℝ P p :=
    (hP.eventually (by norm_num)).mono (fun p hp => hp.differentiableAt (by norm_num))
  have hD (p : V ι) (hp : DifferentiableAt ℝ P p) (v : V ι) :
      fderiv ℝ f p v = L (fderiv ℝ P p v) := by
    have hh := L.hasFDerivAt.comp p hp.hasFDerivAt
    change HasFDerivAt f _ p at hh
    rw [hh.fderiv]
    rfl
  rw [vectorDiv_coord I _ z hU]
  have hc (i : ι) (hi : i ∈ I) :
      (fun p => (fderiv ℝ P p (skewCol I S i p)) k) =ᶠ[𝓝 z]
        fun p => ∑ j ∈ I, partialD j f p * S j i p := by
    filter_upwards [hnear] with p hp
    change L (fderiv ℝ P p (skewCol I S i p)) = _
    rw [← hD p hp]
    simp only [skewCol,map_sum,map_smul,partialD,smul_eq_mul,mul_comm]
  have hDiv :
      noiseDiv I (fun i p => (fderiv ℝ P p (skewCol I S i p)) k) z =
        noiseDiv I (fun i p => ∑ j ∈ I, partialD j f p * S j i p) z := by
    unfold noiseDiv adjoint partialD
    refine sum_congr rfl fun i hi => ?_
    exact congrArg₂ (fun x y => z i*x-y)
      (hc i hi).eq_of_nhds (congrArg (fun M : V ι →L[ℝ] ℝ => M (basisDir i)) (hc i hi).fderiv_eq)
  rw [hDiv,noiseDiv_skew_pullback I S f z hF hS hSkew]
  change _ = L (fderiv ℝ P z _)
  rw [← hD z (hP.differentiableAt (by norm_num))]
  simp only [map_sum,map_smul,smul_eq_mul,partialD,mul_comm]

/-- The same skew field can be pulled back by the genuine inverse
Jacobian. This is the cancellation used to replace
`J δ(S Jᵀ)` by `δ(J S Jᵀ)` on the signed ordered path. -/
theorem inverse_noiseDiv_skew_left (I : Finset ι)
    (S : ι → ι → V ι → ℝ) (P : V ι → V ι) (z : V ι)
    (J : V ι →L[ℝ] V ι) (hInv : J.comp (fderiv ℝ P z) = ContinuousLinearMap.id ℝ (V ι))
    (hP : ContDiffAt ℝ 2 P z)
    (hS : ∀ j ∈ I, ∀ i ∈ I, DifferentiableAt ℝ (S j i) z)
    (hSkew : ∀ j ∈ I, ∀ i ∈ I, S j i z = -(S i j z)) :
    J (vectorDiv I (fun i p => fderiv ℝ P p (skewCol I S i p)) z) =
      ∑ j ∈ I, noiseDiv I (S j) z • basisDir j := by
  rw [vectorDiv_skew_pullback I S P z hP hS hSkew]
  change (J.comp (fderiv ℝ P z)) _ = _
  rw [hInv]
  rfl

end Vector

end
end ColdStartV13.SignedAngularSkewRule
#print axioms ColdStartV13.SignedAngularSkewRule.noiseDiv_skew_pullback
#print axioms ColdStartV13.SignedAngularSkewRule.vectorDiv_skew_pullback
#print axioms ColdStartV13.SignedAngularSkewRule.inverse_noiseDiv_skew_left
