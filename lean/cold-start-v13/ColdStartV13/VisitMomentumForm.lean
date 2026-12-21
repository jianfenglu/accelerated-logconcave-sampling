import ColdStartV13.WeightedRowBochner
import ColdStartV13.VisitMatrixCoordinates

/-! Appendix B momentum form for the actual relative Gaussian score
Hessian Q=I−D²W under a normalized conditional Gibbs momentum law. -/
namespace ColdStartV13.VisitMomentumForm

open Finset Real MeasureTheory ProbabilityTheory InnerProductSpace WithLp
open ColdStartV13.GaussianGibbsIBP ColdStartV13.WeightedRowBochner
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.VisitMatrixCoordinates
open scoped RealInnerProductSpace ContDiff

open private partial_contDiff partial_compact partial_swap from ColdStartV13.GaussianSobolev

noncomputable section
variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))

def relativeMomentumScore (W : V I → ℝ) (j : I) (x : V I) : ℝ := x j-partialD j W x
def qEntry (W : V I → ℝ) (i j : I) (x : V I) : ℝ :=
  (if i=j then 1 else 0)-partialD i (partialD j W) x

def qCoordinates (W : V I → ℝ) (x : V I) : Mat I :=
  toLp 2 (fun ij => qEntry W ij.1 ij.2 x)

theorem qEntry_score_derivative (W : V I → ℝ) (hW : ContDiff ℝ 2 W) (i j : I) (x : V I) :
    partialD i (relativeMomentumScore W j) x = qEntry W i j x := by
  let L : V I →L[ℝ] ℝ := EuclideanSpace.proj j
  have h := (L.hasFDerivAt (x := x)).sub
    (((partial_contDiff (k := 1) hW j).differentiable_one x).hasFDerivAt)
  unfold partialD at h ⊢
  change fderiv ℝ ((⇑L)-(fun x => fderiv ℝ W x (basisDir j))) x (basisDir i) = _
  rw [h.fderiv]
  unfold qEntry partialD basisDir
  change L (EuclideanSpace.single i 1)-_ = _
  change (EuclideanSpace.single i (1:ℝ)) j - _ = _
  rw [PiLp.single_apply]
  by_cases h : i=j
  · subst j; rfl
  · simp only [h,Ne.symm h,ite_false]
    rfl

theorem qEntry_symmetric (W : V I → ℝ) (hW : ContDiff ℝ 2 W) (i j : I) (x : V I) :
    qEntry W i j x = qEntry W j i x := by
  unfold qEntry
  rw [partial_swap hW i j]
  by_cases h : i=j
  · subst j; rfl
  · simp only [h,Ne.symm h,ite_false]

def momentumQTest (W : V I → ℝ) (R : A → I → V I → ℝ) (x : V I) : ℝ :=
  ∑ k, ∑ i, ∑ j, R k i x*(qEntry W i j x*R k j x)

def rowSquare (R : A → I → V I → ℝ) (x : V I) : ℝ := ∑ k, ∑ i, (R k i x)^2

def rowDerivSquare (R : A → I → V I → ℝ) (x : V I) : ℝ :=
  ∑ k, ∑ i, ∑ j, (partialD j (R k i) x)^2

theorem q_test_pointwise (W : V I → ℝ) (R : A → I → V I → ℝ) (x : V I) :
    momentumQTest W R x = rowSquare R x -
      ∑ k, ∑ i, ∑ j, R k i x*(partialD i (partialD j W) x*R k j x) := by
  classical
  unfold momentumQTest rowSquare qEntry
  simp_rw [sub_mul,mul_sub,sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  simp [pow_two]

/-- The manuscript's form Q:RᵀR ≤ ‖R‖²+‖DR‖² for the actual
conditional momentum potential, initially on smooth compact tests. -/
theorem conditional_momentum_form_compact (W : V I → ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => exp (-W x)) (volume : Measure (V I)))
    (R : A → I → V I → ℝ) (hR : ∀ k i, ContDiff ℝ 2 (R k i))
    (hC : ∀ k i, HasCompactSupport (R k i)) :
    (∫ x, momentumQTest W R x ∂gibbs W) ≤
      (∫ x, rowSquare R x ∂gibbs W)+(∫ x, rowDerivSquare R x ∂gibbs W) := by
  let μ := gibbs W
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  let H := fun k i j x => R k i x*(partialD i (partialD j W) x*R k j x)
  let F := fun k i x => (R k i x)^2
  let D := fun k i j x => (partialD j (R k i) x)^2
  have hI (k : A) (i j : I) : Integrable (H k i j) μ := by
    have hH := (partial_contDiff (k := 0) (partial_contDiff (k := 1) hW j) i).continuous
    exact ((hR k i).continuous.mul (hH.mul (hR k j).continuous)).integrable_of_hasCompactSupport
      (hC k i).mul_right
  have hF (k : A) (i : I) : Integrable (F k i) μ := by
    have hc := (hR k i).continuous
    have hi : Integrable (R k i*R k i) μ :=
      (hc.mul hc).integrable_of_hasCompactSupport (hC k i).mul_right
    simpa only [F,pow_two] using (show Integrable (fun x => R k i x*R k i x) μ from hi)
  have hD (k : A) (i j : I) : Integrable (D k i j) μ := by
    have h := (partial_contDiff (k:=1) (hR k i) j).continuous
    have hi : Integrable (partialD j (R k i)*partialD j (R k i)) μ :=
      (h.mul h).integrable_of_hasCompactSupport (partial_compact (hC k i) j).mul_right
    simpa only [D,pow_two] using (show Integrable (fun x => partialD j (R k i) x*partialD j (R k i) x) μ from hi)
  have hFA : Integrable (rowSquare R) μ :=
    integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun i _ => hF k i))
  have hHA : Integrable (fun x => ∑ k,∑ i,∑ j, H k i j x) μ :=
    integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hI k i j)))
  have hQ :
      (∫ x, momentumQTest W R x ∂μ) =
        (∫ x, rowSquare R x ∂μ)-(∫ x,∑ k,∑ i,∑ j, H k i j x ∂μ) := by
    simp_rw [q_test_pointwise]
    exact integral_sub hFA hHA
  have hB := weighted_matrix_bochner_le W hW hZ R hR hC
  have hLn : 0 ≤ ∑ k, ∫ x, (divergence W (R k) x)^2 ∂μ :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hResult : 0 ≤ ∑ k, (∑ i, ∑ j, ∫ x, H k i j x ∂μ)+
      ∑ k, ∑ i, ∑ j, ∫ x, D k i j x ∂μ := by
    have hh := hLn.trans hB
    change 0 ≤ ∑ k, ((∑ i, ∑ j, ∫ x, H k i j x ∂μ)+
      ∑ i, ∑ j, ∫ x, D k i j x ∂μ) at hh
    simpa only [sum_add_distrib] using hh
  have hHEq : (∫ x, ∑ k,∑ i,∑ j, H k i j x ∂μ) =
      ∑ k, ∑ i, ∑ j, ∫ x, H k i j x ∂μ := by
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hI k i j)))]
    apply sum_congr rfl
    intro k _
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI k i j))]
    exact sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => hI k i j))
  have hDEq : (∫ x, rowDerivSquare R x ∂μ) = ∑ k, ∑ i, ∑ j, ∫ x, D k i j x ∂μ := by
    change (∫ x, ∑ k,∑ i,∑ j, D k i j x ∂μ) = _
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hD k i j)))]
    apply sum_congr rfl
    intro k _
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hD k i j))]
    exact sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => hD k i j))
  change (∫ x, momentumQTest W R x ∂μ) ≤
      (∫ x, rowSquare R x ∂μ)+(∫ x, rowDerivSquare R x ∂μ)
  rw [hQ,hHEq,hDEq]
  linarith

end
end ColdStartV13.VisitMomentumForm
