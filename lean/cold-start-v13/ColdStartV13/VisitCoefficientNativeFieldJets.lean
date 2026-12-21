import ColdStartV13.VisitCoefficientNativeTwoFields
/-! Differentiate the literal two corrected fields along exactly their
priced directions. T may include a nonlinear earlier center; it only has
to be fixed in the displayed directions. -/
namespace ColdStartV13.VisitCoefficientNativeFieldJets
open Finset InnerProductSpace MeasureTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitCoefficientGlobalBochner ColdStartV13.VisitCoefficientProjectedBochner
open ColdStartV13.VisitCoefficientTwoRows ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientScoreMotion ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.GainAxisWeightedInverse ColdStartV13.ClockFittedAllSlots
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientMixedCosts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {m d₀ : ℕ}
local notation "W" => V I
local notation "Op" => W→L[ℝ]W
local notation "X" => Space d₀
local notation "Y" => ArraySpace m d₀
local notation "K₀" => Fin (Module.finrank ℝ X)

def readEntry (i j : I) : Op→L[ℝ]ℝ := (EuclideanSpace.proj i : W→L[ℝ]ℝ).comp
  (ContinuousLinearMap.apply ℝ W (basisDir j))

theorem first_jet (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1)
    (e h : Fin m→ℝ) (T : Y→W) (hT : Differentiable ℝ T) (P : Y→L[ℝ]W) (F : W→Op)
    (hF : ContDiff ℝ 2 F) (i j : I) (y v : Y) :
    let u := P (velocity μ β e h y)
    fderiv ℝ (first μ β e h T P F i j) y v =
      entry (d F (T y) (P (lift h (Q μ β (normalizedRead β e y) ((lift e).adjoint v))))) i j+
      entry (dd F (T y) u (fderiv ℝ T y v)) i j := by
  intro u
  let w := velocity μ β e h
  let A := fun z=>fderiv ℝ F (T z)
  let V₁ := fun z=>P (w z)
  have hdA := ((hF.fderiv_right (m:=1) (by norm_num)).differentiable_one (T y)).hasFDerivAt.comp y (hT y).hasFDerivAt
  have hdV := P.hasFDerivAt.comp y ((velocity_C2 μ hb e h).differentiable (by norm_num) y).hasFDerivAt
  have hv := (readEntry i j).hasFDerivAt.comp y (hdA.clm_apply hdV)
  rw [show fderiv ℝ (first μ β e h T P F i j) y=_ from hv.fderiv]
  change readEntry i j (fderiv ℝ F (T y) (P (fderiv ℝ w y v))+
    fderiv ℝ (fderiv ℝ F) (T y) (fderiv ℝ T y v) u)=_
  rw [map_add,show fderiv ℝ w y v=_ from velocity_spatial_derivative μ hb e h y v,
    dd_apply F _ u _ hF]
  rfl

omit [DecidableEq I] in
theorem second_jet (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1)
    (e h : Fin m→ℝ) (hperp : (∑ j,e j*h j)=0)
    (T : Y→W) (hT : Differentiable ℝ T) (P : Y→L[ℝ]W) (F : W→Op) (hF : Differentiable ℝ F)
    (i : I) (k : K₀) (y : Y) (u : X) :
    let x := normalizedRead β e y
    fderiv ℝ (second μ β e T P F i k) y (lift h u)=
      (d F (T y) (fderiv ℝ T y (lift h u)) (P (lift e (Q μ β x (stdOrthonormalBasis ℝ X k))))) i := by
  intro x
  let pr := (EuclideanSpace.proj i : W→L[ℝ]ℝ)
  let R := normalizedRead (d:=d₀) β e
  let A := P.comp (lift e)
  let Eₖ := ContinuousLinearMap.apply ℝ X (stdOrthonormalBasis ℝ X k)
  have hq : ContDiff ℝ 1 (Q μ β) := ((z_C2 μ hb).fderiv_right (m:=1) (by norm_num)).const_smul (β⁻¹ : ℝ)
  have hqread := (((hq.differentiable one_ne_zero x).hasFDerivAt).comp y R.hasFDerivAt)
  have hqv := A.hasFDerivAt.comp y (Eₖ.hasFDerivAt.comp y hqread)
  have hF' := (hF (T y)).hasFDerivAt.comp y (hT y).hasFDerivAt
  have hpr := pr.hasFDerivAt.comp y (hF'.clm_apply hqv)
  rw [show fderiv ℝ (second μ β e T P F i k) y=_ from hpr.fderiv]
  have hz : R (lift h u)=0 := by simp [R,normalizedRead,orthogonal_lift e h hperp]
  simp only [ContinuousLinearMap.comp_apply,add_apply,
    hz,map_zero,zero_add]
  rfl
end
end ColdStartV13.VisitCoefficientNativeFieldJets
#print axioms ColdStartV13.VisitCoefficientNativeFieldJets.first_jet
#print axioms ColdStartV13.VisitCoefficientNativeFieldJets.second_jet
