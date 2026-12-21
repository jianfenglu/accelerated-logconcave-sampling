import ColdStartV13.WarmOffDiagonalSkew
import ColdStartV13.GainClockNativeMark
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The actual two-block skew tensor used by the local Gaussian clock.
The product-coordinate norm and polar sign are literal. -/
namespace ColdStartV13.PhysicalBlockSkew
open InnerProductSpace Finset
open ColdStartV13.GaussianSobolev
open ColdStartV13.ClockWeightedSkew ColdStartV13.WarmOffDiagonalSkew
open ColdStartV13.LocalZeroGainLag ColdStartV13.WarmClockFibre
open ColdStartV13.GainClockNativeMark ColdStartV13.GainClockSecond
open scoped InnerProduct ContDiff
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def blockBasis (ι : Type*) [Fintype ι] : Module.Basis (ι ⊕ ι) ℝ (V ι×V ι) :=
  (EuclideanSpace.basisFun ι ℝ).toBasis.prod (EuclideanSpace.basisFun ι ℝ).toBasis

def blockOperator (δ : ℝ) (m : V ι→L[ℝ]V ι) : (V ι×V ι)→L[ℝ](V ι×V ι) :=
  ((δ • m).comp (ContinuousLinearMap.snd ℝ (V ι) (V ι))).prod
    ((-δ • m†).comp (ContinuousLinearMap.fst ℝ (V ι) (V ι)))

def blockField (δ : ℝ) (M : V ι→V ι→L[ℝ]V ι) (z : V ι×V ι) :
    (V ι×V ι)→L[ℝ](V ι×V ι) := blockOperator δ (M z.1)

omit [DecidableEq ι] in
theorem blockOperator_apply (δ : ℝ) (m : V ι→L[ℝ]V ι) (z : V ι×V ι) :
    blockOperator δ m z=(δ • m z.2,-δ • (m†) z.1) := rfl

omit [DecidableEq ι] in
theorem blockOperator_norm (δ : ℝ) (m : V ι→L[ℝ]V ι) :
    ‖blockOperator δ m‖≤|δ| * ‖m‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [blockOperator_apply,Prod.norm_def]
  apply max_le
  · rw [norm_smul,Real.norm_eq_abs]
    have h₁ : ‖m z.2‖≤‖m‖*‖z‖ := (m.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le z) (ContinuousLinearMap.opNorm_nonneg _))
    exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg δ)).trans_eq (mul_assoc _ _ _).symm
  · rw [norm_smul,Real.norm_eq_abs,abs_neg]
    have hM : ‖m†‖=‖m‖ := ContinuousLinearMap.adjoint.norm_map _
    have h₁ : ‖(m†) z.1‖≤‖m‖*‖z‖ := ((m†).le_opNorm z.1).trans
      (by rw [hM]; exact mul_le_mul_of_nonneg_left (norm_fst_le z) (ContinuousLinearMap.opNorm_nonneg _))
    exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg δ)).trans_eq (mul_assoc _ _ _).symm

theorem blockBasis_inl (i : ι) : blockBasis ι (Sum.inl i)=(basisDir i,0) := by
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  have he : b i=basisDir i := EuclideanSpace.basisFun_apply ι ℝ i
  exact Prod.ext ((b.prod_apply_inl_fst b i).trans he) (b.prod_apply_inl_snd b i)

theorem blockBasis_inr (i : ι) : blockBasis ι (Sum.inr i)=(0,basisDir i) := by
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  have he : b i=basisDir i := EuclideanSpace.basisFun_apply ι ℝ i
  exact Prod.ext (b.prod_apply_inr_fst b i) ((b.prod_apply_inr_snd b i).trans he)

omit [DecidableEq ι] in
theorem blockBasis_coord_inl (z : V ι×V ι) (i : ι) :
    (blockBasis ι).coord (Sum.inl i) z=z.1 i := rfl

omit [DecidableEq ι] in
theorem blockBasis_coord_inr (z : V ι×V ι) (i : ι) :
    (blockBasis ι).coord (Sum.inr i) z=z.2 i := rfl

theorem adjoint_coord (m : V ι→L[ℝ]V ι) (i j : ι) :
    ((m†) (basisDir i)) j=(m (basisDir j)) i := by
  have h := ContinuousLinearMap.adjoint_inner_left m (basisDir j) (basisDir i)
  simpa only [basisDir,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
    map_one,mul_one,one_mul,conj_trivial] using h

theorem blockField_skew (δ : ℝ) (M : V ι→V ι→L[ℝ]V ι) (z : V ι×V ι) :
    ∀ j l, (blockBasis ι).coord j (blockField δ M z (blockBasis ι l)) =
      -(blockBasis ι).coord l (blockField δ M z (blockBasis ι j)) := by
  intro j l
  unfold blockField
  rcases j with j|j <;> rcases l with l|l <;>
    simp only [blockBasis_inl,blockBasis_inr,blockOperator_apply,blockBasis_coord_inl,
      blockBasis_coord_inr,map_zero,smul_zero,PiLp.smul_apply,smul_eq_mul,adjoint_coord] <;>
    first | change (0:ℝ)=-0; ring | ring

omit [DecidableEq ι] in
theorem warm_block_G_unchanged (δ : ℝ) (M : V ι→V ι→L[ℝ]V ι) (ell : V ι→ℝ)
    (y : V ι) (c : ℝ) (z : V ι×V ι) (hell : DifferentiableAt ℝ ell (gainRead y c z)) :
    (skewVelocity (blockBasis ι) (warmPotential ell y c) (blockField δ M) z).2 =
      (skewVelocity (blockBasis ι) referencePotential (blockField δ M) z).2 := by
  unfold blockBasis
  apply warm_skew_G_eq_fresh _ _ _ ell y c z hell
  intro a w
  change (-δ • ((M a.1)†) (0:V ι)) = 0
  rw [map_zero,smul_zero]

end
end ColdStartV13.PhysicalBlockSkew
