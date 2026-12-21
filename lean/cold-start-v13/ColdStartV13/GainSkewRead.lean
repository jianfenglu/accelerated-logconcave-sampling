import ColdStartV13.GainSkewScalar
/-! First exact endpoint derivative along the scalar skew clock. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped NNReal Topology

namespace ColdStartV13.GainSkewRead

open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GainSkewScalar
open ColdStartV13.ForceMixing

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The first derivative read after Eq. (skew). This uses the actual
inverse derivative, so its negative sign is certified independently
of any later two-gain approximation. -/
theorem skew_endpoint_read_derivative
    (A : E×E→E) (x : E) (φ : E≃E)
    (hφ : ContDiff ℝ 1 φ) (hφI : ContDiff ℝ 1 φ.symm)
    (hφA : ∀ w, φ w = A (x,w))
    (δ : ℝ) (W G : ℝ→E) {u : ℝ}
    (hW : HasDerivAt W
      (δ • ((-((fderiv ℝ φ.symm (φ (W u))).comp
        (fderiv ℝ (fun b => A (b,W u)) x))) (G u))) u) :
    HasDerivAt (fun t => A (x,W t))
      (-δ • (fderiv ℝ (fun b => A (b,W u)) x) (G u)) u := by
  let w := W u
  let J := fderiv ℝ (⇑φ.symm) (φ w)
  let B := fderiv ℝ (⇑φ) w
  let C := fderiv ℝ (fun b => A (b,w)) x
  have hB : HasFDerivAt (⇑φ) B w := (hφ.differentiable one_ne_zero w).hasFDerivAt
  have hJ : HasFDerivAt (⇑φ.symm) J (φ w) :=
    (hφI.differentiable one_ne_zero (φ w)).hasFDerivAt
  have hBJ : B.comp J = ContinuousLinearMap.id ℝ E := by
    have hB' : HasFDerivAt (⇑φ) B (φ.symm (φ w)) := by rwa [φ.symm_apply_apply]
    have h := (hB'.comp (φ w) hJ).fderiv
    rw [show (⇑φ ∘ ⇑φ.symm : E→E) = id from funext φ.apply_symm_apply,fderiv_id] at h
    exact h.symm
  have h := hB.comp_hasDerivAt u hW
  have hEq : (⇑φ ∘ W : ℝ→E) = fun t => A (x,W t) := funext fun t => hφA (W t)
  rw [hEq] at h
  refine h.congr_deriv ?_
  change B (δ • ((-(J.comp C)) (G u))) = -δ • C (G u)
  rw [neg_apply,map_smul,map_neg]
  have hh : B (J (C (G u))) = C (G u) := by
    change (B.comp J) (C (G u)) = C (G u)
    rw [hBJ,ContinuousLinearMap.id_apply]
  rw [ContinuousLinearMap.comp_apply,hh,smul_neg,neg_smul]

end
end ColdStartV13.GainSkewRead
