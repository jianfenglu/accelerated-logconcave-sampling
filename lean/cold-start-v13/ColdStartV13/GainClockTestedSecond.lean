import ColdStartV13.GainClockGaussianQuadratic
import ColdStartV13.GainClockSecond

/-! Exact conditional Gaussian energy of the true second-clock mark. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Finset
namespace ColdStartV13.GainClockTestedSecond
open ColdStartV13.GaussianSobolev ColdStartV13.GainClockGaussianQuadratic
open ColdStartV13.GainClockSecond

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem basisDir_sum (v : V ι) : (∑ j, v j • basisDir j) = v := by
  apply PiLp.ext
  intro j
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) j) (∑ i, v i • basisDir i) = v j
  rw [map_sum,sum_eq_single j]
  · simp [basisDir,EuclideanSpace.single]
  · intro i _ hi
    simp [basisDir,EuclideanSpace.single,Ne.symm hi]
  · simp

private theorem bilinear_diag_coordinate (T : V ι→L[ℝ]V ι→L[ℝ]ℝ) (g : V ι) :
    T g g = ∑ i, g i * row (fun i j => T (basisDir i) (basisDir j)) i g := by
  have h (L : V ι→L[ℝ]ℝ) : L g = ∑ j, g j*L (basisDir j) := by
    nth_rw 1 [← basisDir_sum g]
    simp only [map_sum,map_smul,smul_eq_mul]
  nth_rw 1 [← basisDir_sum g]
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul,row_eq]
  apply sum_congr rfl
  intro i _
  rw [h]
  congr 1
  exact sum_congr rfl (fun j _ => mul_comm _ _)

/-- Quadratic coefficient of the actual tested mark, without forcing a
symmetry assumption on the contribution from the derivative of M. -/
def testedCoefficients (δ : ℝ) (M : V ι→V ι→L[ℝ]V ι)
    (Q : V ι→V ι) (w v : V ι) (i j : ι) : ℝ :=
  (innerSL ℝ v) (δ^2 • (
    (fderiv ℝ (fderiv ℝ Q) w (M w (basisDir i))) (M w (basisDir j)) +
    fderiv ℝ Q w (fderiv ℝ M w (M w (basisDir i)) (basisDir j))))

/-- The term from the vertical ODE, before the trace cancellation. -/
def testedDrift (δ : ℝ) (M : V ι→V ι→L[ℝ]V ι)
    (B Q : V ι→V ι) (w v : V ι) : ℝ :=
  (innerSL ℝ v) (δ^2 • fderiv ℝ Q w (M w (B w)))

theorem tested_acceleration_coordinate (δ : ℝ) (M : V ι→V ι→L[ℝ]V ι)
    (B Q : V ι→V ι) (w v g : V ι) :
    (innerSL ℝ v) (skewAcceleration δ M B Q (w,g)) =
      testedDrift δ M B Q w v + ∑ i, g i*row (testedCoefficients δ M Q w v) i g := by
  let H := (fderiv ℝ (fderiv ℝ Q) w).bilinearComp (M w) (M w)
  let D := (fderiv ℝ M w).bilinearComp (M w) (ContinuousLinearMap.id ℝ (V ι))
  let K := ContinuousLinearMap.compL ℝ (V ι) (V ι) (V ι) (fderiv ℝ Q w)
  let R := ContinuousLinearMap.compL ℝ (V ι) (V ι) ℝ (innerSL ℝ v)
  let T : V ι→L[ℝ]V ι→L[ℝ]ℝ := R.comp (δ^2 • (H + K.comp D))
  have hT (y z : V ι) : T y z = (innerSL ℝ v) (δ^2 • (
      (fderiv ℝ (fderiv ℝ Q) w (M w y)) (M w z) +
       fderiv ℝ Q w (fderiv ℝ M w (M w y) z))) := by
    simp only [T,H,D,K,R,ContinuousLinearMap.comp_apply,ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.id_apply,add_apply,smul_apply]
  have hCoeff : (fun i j => T (basisDir i) (basisDir j)) = testedCoefficients δ M Q w v :=
    funext (fun i => funext (fun j => hT (basisDir i) (basisDir j)))
  rw [← hCoeff,← bilinear_diag_coordinate T g,hT]
  simp only [skewAcceleration,testedDrift,map_smul,map_add,smul_eq_mul]
  ring

/-- Exact Gaussian square of the tested second-clock physical expression,
conditional on the horizontal input w. Together with actual clock
stationarity this retains the drift/trace cancellation needed to avoid
estimating the uncentered spare row by its norm. -/
theorem tested_acceleration_conditional_energy (δ : ℝ) (M : V ι→V ι→L[ℝ]V ι)
    (B Q : V ι→V ι) (w v : V ι) :
    let A := testedCoefficients δ M Q w v
    let c := testedDrift δ M B Q w v
    (∫ g, ((innerSL ℝ v) (skewAcceleration δ M B Q (w,g)))^2 ∂stdGaussian (V ι)) =
      (c+∑ i, A i i)^2 + ((∑ i, ∑ j, (A i j)^2) + ∑ i, ∑ j, A i j * A j i) := by
  dsimp only
  simp_rw [tested_acceleration_coordinate]
  exact affine_quadratic_gaussian_energy _ _

end
end ColdStartV13.GainClockTestedSecond
