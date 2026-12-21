import ColdStartV13.VisitCoefficientPhysicalMatrixPrice
import ColdStartV13.VisitCoefficientPhysicalEndpoint
import ColdStartV13.VisitCoefficientRestrictedJets
/-! Native corrected row as two concrete test fields in the manuscript's
physical coordinates. The second uses exactly the same ONB of score
Hessian columns as the price table, not a fresh spanning family. -/
namespace ColdStartV13.VisitCoefficientNativeTwoFields
open Finset InnerProductSpace MeasureTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitCoefficientGlobalBochner ColdStartV13.VisitCoefficientProjectedBochner
open ColdStartV13.VisitCoefficientTwoRows ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientScoreMotion ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.GainAxisWeightedInverse ColdStartV13.ClockFittedAllSlots
open private basisDir_sum_local from ColdStartV13.ClockFittedAllSlots
noncomputable section
variable {A I K : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] [Fintype K]
local notation "W" => V I
local notation "Op" => W→L[ℝ]W

omit [DecidableEq A] [DecidableEq I] in
def cols (T : V I→L[ℝ]V A) (b : OrthonormalBasis K ℝ (V I)) : Matrix A K ℝ :=
  fun i j=>T (b j) i

omit [DecidableEq I] in
theorem cols_dir (T : V I→L[ℝ]V A) (b : OrthonormalBasis K ℝ (V I)) (j : K) :
    dir (cols T b) j=T (b j) := basisDir_sum_local _

omit [DecidableEq A] [DecidableEq I] in
theorem assembled (T : V I→L[ℝ]V A) (b : OrthonormalBasis K ℝ (V I)) (F : V A→V I) (y : V A) :
    assemble (cols T b) (fun j z=>inner ℝ (b j) (F z)) y=T (F y) := by
  have h := congrArg T (b.sum_repr (F y))
  rw [map_sum] at h
  simp only [b.repr_apply_apply,map_smul] at h
  ext i
  have hh := congrArg (fun x : V A=>x i) h
  change (∑ j,cols T b i j * inner ℝ (b j) (F y))=_
  change (PiLp.proj (𝕜:=ℝ) 2 (fun _ : A=>ℝ) i (∑ j,_))=_ at hh
  rw [map_sum] at hh
  simpa only [cols,map_smul,smul_eq_mul,PiLp.proj_apply,mul_comm] using hh

omit [DecidableEq A] [DecidableEq I] in
theorem cols_norm (T : V I→L[ℝ]V A) (b : OrthonormalBasis K ℝ (V I)) :
    ∀ v : K→ℝ,(∑ i,(∑ j,cols T b i j*v j)^2)≤‖T‖^2*∑ j,(v j)^2 := by
  intro v
  let x := b.repr.symm (WithLp.toLp 2 v)
  have hr (k : K) : inner ℝ (b k) x=v k := by
    rw [←b.repr_apply_apply]
    change b.repr (b.repr.symm (WithLp.toLp 2 v)) k=v k
    rw [b.repr.apply_symm_apply]
  have h:= assembled T b (fun _=>x) (0:V A)
  have hcoord (i : A) : (∑ j,cols T b i j*v j)=T x i := by
    have hh := congrArg (fun w : V A=>w i) h
    change (∑ j,cols T b i j*inner ℝ (b j) x)=_ at hh
    simpa only [hr] using hh
  have hx : ‖x‖^2=∑ j,v j^2 := by rw [←b.sum_sq_inner_right x];simp only [hr]
  simp_rw [hcoord]
  rw [←EuclideanSpace.real_norm_sq_eq,←hx,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2

def rowMap (P : V A→L[ℝ]W) (i : I) : Op→L[ℝ]V A :=
  P.adjoint.comp ((ContinuousLinearMap.apply ℝ W (basisDir i)).comp
    (ContinuousLinearMap.adjoint : Op≃ₗᵢ[ℝ]Op).toContinuousLinearEquiv.toContinuousLinearMap)

variable {m d₀ : ℕ}
local notation "X" => Space d₀
local notation "Y" => ArraySpace m d₀
local notation "K₀" => Fin (Module.finrank ℝ X)
def Nrow (T : Y→W) (P : Y→L[ℝ]W) (F : W→Op) (i : I) (y : Y) := rowMap P i (F (T y))
def first (μ : Measure X) (β : ℝ) (e h : Fin m→ℝ) (T : Y→W) (P : Y→L[ℝ]W)
    (F : W→Op) (i j : I) (y : Y) := entry (d F (T y) (P (velocity μ β e h y))) i j
def second (μ : Measure X) (β : ℝ) (e : Fin m→ℝ) (T : Y→W) (P : Y→L[ℝ]W)
    (F : W→Op) (i : I) (k : K₀) (y : Y) :=
  F (T y) (P (lift e (Q μ β (normalizedRead β e y) ((stdOrthonormalBasis ℝ X) k)))) i

theorem exact_fields (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1)
    (e h : Fin m→ℝ) (T : Y→W) (hT : Differentiable ℝ T) (P : Y→L[ℝ]W) (F : W→Op)
    (hF : Differentiable ℝ F) (i : I) (y : Y)
    (ht : fderiv ℝ T y (velocity μ β e h y)=P (velocity μ β e h y)) :
    correctedRow μ β e h (Nrow T P F i) y=
      assemble (cols P.adjoint (EuclideanSpace.basisFun I ℝ)) (first μ β e h T P F i) y -
      assemble (cols (lift h) (stdOrthonormalBasis ℝ X)) (second μ β e T P F i) y := by
  let w := velocity μ β e h
  let q := Q μ β (normalizedRead β e y)
  let S := d F (T y) (P (w y))
  have hN := (rowMap P i).hasFDerivAt.comp y ((hF (T y)).hasFDerivAt.comp y (hT y).hasFDerivAt)
  have hd : fderiv ℝ (Nrow T P F i) y (w y)=P.adjoint (S.adjoint (basisDir i)) := by
    rw [show fderiv ℝ (Nrow T P F i) y = _ from hN.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    rw [show fderiv ℝ T y (w y)=_ from ht];rfl
  have hf := assembled P.adjoint (EuclideanSpace.basisFun I ℝ) (fun _=>S.adjoint (basisDir i)) y
  have hv (j : I) : inner ℝ (EuclideanSpace.basisFun I ℝ j) (S.adjoint (basisDir i))=
      first μ β e h T P F i j y := by
    rw [EuclideanSpace.basisFun_apply,S.adjoint_inner_right]
    simp only [basisDir,EuclideanSpace.inner_single_right]
    simp [first,entry,S,w,basisDir]
  have hf' : assemble (cols P.adjoint (EuclideanSpace.basisFun I ℝ)) (first μ β e h T P F i) y=
      P.adjoint (S.adjoint (basisDir i)) := by
    ext l
    simpa only [assemble,projected,hv] using congrArg (fun v : Y=>v l) hf
  let base := q ((lift e).adjoint (Nrow T P F i y))
  have hg := assembled (lift h) (stdOrthonormalBasis ℝ X) (fun _=>base) y
  have hgk (k : K₀) : inner ℝ (stdOrthonormalBasis ℝ X k) base=second μ β e T P F i k y := by
    let u := stdOrthonormalBasis ℝ X k
    change inner ℝ u (q ((lift e).adjoint (P.adjoint ((F (T y)).adjoint (basisDir i)))))=_
    rw [real_inner_comm,show ∀ v,q v=Q μ β (normalizedRead β e y) v from fun _=>rfl,
      Q_symmetric μ hβ,(lift e).adjoint_inner_right,P.adjoint_inner_right,(F (T y)).adjoint_inner_right]
    simp [second,basisDir,EuclideanSpace.inner_single_right,u]
  have hg' : assemble (cols (lift h) (stdOrthonormalBasis ℝ X)) (second μ β e T P F i) y=lift h base := by
    ext l
    simpa only [assemble,projected,hgk] using congrArg (fun v : Y=>v l) hg
  rw [hf',hg']
  exact congrArg (fun v=>v-lift h base) hd
end
end ColdStartV13.VisitCoefficientNativeTwoFields
#print axioms ColdStartV13.VisitCoefficientNativeTwoFields.cols_norm
#print axioms ColdStartV13.VisitCoefficientNativeTwoFields.exact_fields
