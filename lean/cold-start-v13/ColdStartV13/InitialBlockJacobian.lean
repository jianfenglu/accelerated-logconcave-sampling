import ColdStartV13.InitialBlockCoordinates
import ColdStartV13.InitialRow

/-! Identification of the endpoint with the source implicit
table, and its actual nonvanishing fibre Jacobian. -/
namespace ColdStartV13.InitialBlockJacobian
open ColdStartV13.InitialBlockCoordinates ColdStartV13.ComparisonTableTree
open ColdStartV13.QuadratureFit ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid ColdStartV13.VisitController
open MeasureTheory Set InnerProductSpace
open scoped NNReal BigOperators ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ} {q L : ℝ}

theorem rootCoeff_endpoint_mean (hp : 1≤p) (j : Clock p) :
    rootCoeff p 1 j = -(1/4:ℝ)*fejer (gridN p) j := by
  let M := (2^p:ℕ)
  have hM : 2 ≤ M := by simpa only [M,pow_one] using Nat.pow_le_pow_right (by decide : 0<2) hp
  let j' : Grid (gridN p) := ⟨j.val, by rw [order_gridN p hp]; exact j.isLt⟩
  have h := weightedFit_integral_mean (Pi.single j' (1:ℝ)) hM (order_gridN p hp)
  rw [rootCoeff_exact hp]
  change ColdStartV13.InitialRow.coeff (gridN p) M 1 j' = _
  unfold ColdStartV13.InitialRow.coeff
  rw [h]
  simp [Pi.single_apply,j']

def lastRoot (p : ℕ) : Clock p := Fin.last ((2^p)^2)

theorem lastRoot_node (p : ℕ) : node ((2^p)^2) (lastRoot p) = 1 := by
  unfold node angle
  change (1-Real.cos (((((2:ℕ)^p)^2:ℕ):ℝ)*Real.pi / ((((2:ℕ)^p)^2:ℕ):ℝ)))/2 = 1
  rw [mul_div_cancel_left₀ _ (by positivity),Real.cos_pi]
  norm_num

theorem initialBlock_exact_endpoint (F : Frame p q L E) (hp : 1≤p) (x z : E) :
    F.rootSolve x z (lastRoot p) = x+(1/2:ℝ) • initialBlock F (x,z) := by
  rw [F.rootSolve_eq]
  unfold rootMatrix rootRight
  rw [lastRoot_node]
  simp_rw [rootCoeff_endpoint_mean hp,mul_smul]
  rw [← Finset.smul_sum]
  unfold initialBlock rootCorrection
  rw [smul_sub,smul_smul,show (1/2:ℝ)*(1/2)=1/4 by norm_num,neg_smul]
  abel

theorem initialBlock_fibre_contDiff (F : Frame p q L E)
    (hF : ∀ r : ℝ, 0 < r → r ≤ 1 → ContDiff ℝ 1 (F.force r)) (x : E) :
    ContDiff ℝ 1 (fun z => initialBlock F (x,z)) :=
  (initialBlock_contDiff F hF one_ne_zero).comp (contDiff_const.prodMk contDiff_id)

theorem initialBlock_fibre_derivative_eq (F : Frame p q L E)
    (hF : ∀ r : ℝ, 0 < r → r ≤ 1 → ContDiff ℝ 1 (F.force r)) (x z : E) :
    fderiv ℝ (fun z => initialBlock F (x,z)) z =
      1-fderiv ℝ (fun v => rootCorrection F (x,v)) z := by
  have hC := (rootCorrection_contDiff F hF one_ne_zero).comp
    (contDiff_const.prodMk (contDiff_id (𝕜:=ℝ) (E:=E)) : ContDiff ℝ 1 (fun z : E => (x,z)))
  exact ((hasFDerivAt_id z).sub ((hC.differentiable one_ne_zero z).hasFDerivAt)).fderiv

theorem initialBlock_fibre_det_pos (F : Frame p q L E) (hp : 1≤p)
    (hsmall : F.lip*(1-F.lip*F.rootBound)⁻¹ < 1)
    (hF : ∀ r : ℝ, 0 < r → r ≤ 1 → ContDiff ℝ 1 (F.force r)) (x z : E) :
    0 < |(fderiv ℝ (fun z => initialBlock F (x,z)) z).det| := by
  let K := fun z : E => rootCorrection F (x,z)
  have hC : ContDiff ℝ 1 K := (rootCorrection_contDiff F hF one_ne_zero).comp
    (contDiff_const.prodMk contDiff_id)
  have hL : LipschitzWith (F.lip*(1-F.lip*F.rootBound)⁻¹) K := by
    change LipschitzWith (F.lip*(1-F.lip*F.rootBound)⁻¹) (rootCorrection F ∘ fun z : E => (x,z))
    simpa using (rootCorrection_lipschitz F hp).comp ((LipschitzWith.const x).prodMk LipschitzWith.id)
  have hD := ((hC.differentiable one_ne_zero z).hasFDerivAt.le_of_lipschitz hL).trans_lt
    (show (↑(F.lip*(1-F.lip*F.rootBound)⁻¹):ℝ)<1 by exact_mod_cast hsmall)
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit (isUnit_one_sub_of_norm_lt_one hD).unit
  have he : (e : E→L[ℝ] E) = 1-fderiv ℝ K z := (isUnit_one_sub_of_norm_lt_one hD).unit_spec
  rw [initialBlock_fibre_derivative_eq F hF,← he]
  exact abs_pos.mpr e.toLinearEquiv.isUnit_det'.ne_zero

end
end ColdStartV13.InitialBlockJacobian

