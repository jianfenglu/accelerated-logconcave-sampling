import ColdStartV13.GaussianSobolevGrowth
import ColdStartV13.GaussianHilbertSchmidt
import ColdStartV13.ImplicitRowStarCML
open Set Filter MeasureTheory ProbabilityTheory Finset InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
namespace ColdStartV13.SignedAngularWick
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι

private theorem row_parseval (U : E→L[ℝ]ℝ) :
    (∫ g, (U g)^2 ∂stdGaussian E) = ∑ j, (U (basisDir j))^2 := by
  let e := (toDual ℝ E).symm U
  have he (z : E) : inner ℝ e z = U z := toDual_symm_apply
  have hh := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id e e
  rw [covarianceBilin_stdGaussian] at hh
  change inner ℝ e e = _ at hh
  have hint : (∫ g, (U g)^2 ∂stdGaussian E) = ‖e‖^2 := by
    simpa [integral_id_stdGaussian, real_inner_self_eq_norm_sq, pow_two,he] using hh.symm
  rw [hint,EuclideanSpace.real_norm_sq_eq]
  apply sum_congr rfl
  intro j _
  rw [← he,basisDir,EuclideanSpace.inner_single_right]
  simp

/-- The exact Wick identity for a real bilinear form need not assume symmetry.
The diagonal correction is its actual Euclidean trace. -/
theorem centered_quadratic_energy (B : E→L[ℝ]E→L[ℝ]ℝ) :
    let b := fun i j : ι => B (basisDir i) (basisDir j)
    (∫ g:E, (B g g-∑ i, b i i)^2 ∂stdGaussian E) =
      (∑ i,∑ j,(b i j)^2) + ∑ i,∑ j,b i j*b j i := by
  intro b
  let U := fun i : ι => B (basisDir i)
  have hD (i j : ι) : partialD j (U i) = fun _=> b i j := by
    funext g
    exact congrArg (fun (A : E→L[ℝ]ℝ)=>A (basisDir j)) (U i).hasFDerivAt.fderiv
  have hG (i : ι) : GrowthTwo (U i) := by
    apply GrowthTwo.of_lipschitz_and_second_bound (U i).lipschitzWith (M:=0) le_rfl
    intro j k z
    rw [hD]
    simp [partialD]
  have hdiv (g : E) : divergence (fun i=>U i) g = B g g - ∑ i,b i i := by
    simp only [divergence,adjoint,hD,sum_sub_distrib]
    congr 1
    conv_rhs => lhs; arg 2; rw [← ColdStartV13.ImplicitRowStarCML.basisDir_sum g]
    simp [U]
  have hh := GaussianSobolevGrowth.divergence_energy_eq (fun i=>U i)
    (fun i=>(U i).contDiff) hG
  simp only [gaussian_eq_stdGaussian,hdiv,hD,integral_const,probReal_univ,one_smul] at hh
  simpa only [row_parseval] using hh

private theorem row_sq_norm (U : E→L[ℝ]ℝ) :
    (∑ j,(U (basisDir j))^2)=‖U‖^2 := by
  let e := (toDual ℝ E).symm U
  have he (z : E) : inner ℝ e z = U z := toDual_symm_apply
  have hn : ‖e‖=‖U‖ := (toDual ℝ E).symm.norm_map U
  rw [← hn,EuclideanSpace.real_norm_sq_eq]
  apply sum_congr rfl
  intro j _
  rw [← he,basisDir,EuclideanSpace.inner_single_right]
  simp

/-- The centered quadratic estimate pays one dimension, not the two
dimensions of a raw fourth-moment estimate. -/
theorem centered_quadratic_bound (B : E→L[ℝ]E→L[ℝ]ℝ) :
    (∫ g:E, (B g g-∑ i,B (basisDir i) (basisDir i))^2 ∂stdGaussian E)
      ≤ 2*(Fintype.card ι:ℝ)*‖B‖^2 := by
  let b := fun i j:ι=> B (basisDir i) (basisDir j)
  let S := ∑ i,∑ j,(b i j)^2
  have hcross : (∑ i,∑ j,b i j*b j i)≤S := by
    have h := sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
      sum_le_sum (s := (univ : Finset ι)) (fun j _ =>
        show 2*(b i j*b j i)≤(b i j)^2+(b j i)^2 by nlinarith [sq_nonneg (b i j-b j i)]))
    simp only [sum_add_distrib,← mul_sum] at h
    rw [show (∑ i,∑ j,(b j i)^2)=S from sum_comm] at h
    dsimp [S] at *
    linarith
  have hs : S≤(Fintype.card ι:ℝ)*‖B‖^2 := by
    have hb (i:ι) : (∑ j,(b i j)^2)≤‖B‖^2 := by
      rw [show (∑ j,(b i j)^2)=‖B (basisDir i)‖^2 from row_sq_norm (B (basisDir i))]
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa [basisDir,EuclideanSpace.single] using B.le_opNorm (basisDir i)
    exact (sum_le_sum (s:=univ) (fun i _=>hb i)).trans_eq (by simp)
  change (∫ g:E, (B g g-∑ i,b i i)^2 ∂stdGaussian E)≤_
  rw [centered_quadratic_energy]
  change S+(∑ i,∑ j,b i j*b j i)≤_
  linarith


/-- The trace subtracted above really is the expectation on the original Gaussian tape. -/
theorem quadratic_mean (B : E→L[ℝ]E→L[ℝ]ℝ) :
    (∫ g:E, B g g ∂stdGaussian E) = ∑ i,B (basisDir i) (basisDir i) := by
  let U := fun i:ι=>B (basisDir i)
  let e := fun i:ι=>(toDual ℝ E).symm (U i)
  have he (i : ι) (z : E) : inner ℝ (e i) z=U i z := toDual_symm_apply
  have hbase (i : ι) (z : E) : inner ℝ (basisDir i) z=z i := by
    simp [basisDir,EuclideanSpace.inner_single_left]
  have hcoord (i : ι) : MemLp (fun g:E=>g i) 2 (stdGaussian E) := by
    have h := (innerSL ℝ (basisDir i)).comp_memLp' (IsGaussian.memLp_two_id (μ:=stdGaussian E))
    simpa only [show (⇑(innerSL ℝ (basisDir i)) ∘ (id:E→E)) = (fun z:E=>z i) from funext (hbase i)] using h
  have hU (i : ι) : MemLp (U i) 2 (stdGaussian E) := (U i).comp_memLp' IsGaussian.memLp_two_id
  have hf (g : E) : B g g=∑ i,g i*U i g := by
    conv_lhs => lhs; arg 2; rw [← ColdStartV13.ImplicitRowStarCML.basisDir_sum g]
    simp [U]
  conv_lhs => simp only [hf]
  have hI (i:ι) : Integrable (fun g:E=>g i * U i g) (stdGaussian E) := (hcoord i).integrable_mul (hU i)
  rw [integral_finsetSum univ (fun i _=>hI i)]
  apply sum_congr rfl
  intro i _
  have h := covarianceBilin_apply (μ:=stdGaussian E) IsGaussian.memLp_two_id (basisDir i) (e i)
  rw [covarianceBilin_stdGaussian] at h
  change inner ℝ (basisDir i) (e i)=_ at h
  rw [real_inner_comm,he] at h
  simpa [integral_id_stdGaussian,hbase,he] using h.symm


end
end ColdStartV13.SignedAngularWick
#print axioms ColdStartV13.SignedAngularWick.centered_quadratic_energy
#print axioms ColdStartV13.SignedAngularWick.centered_quadratic_bound
#print axioms ColdStartV13.SignedAngularWick.quadratic_mean

