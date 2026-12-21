import ColdStartV13.ClockScoreTestGrowth
import ColdStartV13.ClockC11
import ColdStartV13.ClockInverseCaps
import ColdStartV13.ClockCorrectedFirstWork
import ColdStartV13.WarmSkewGrowth

/-! Turn verified finite-table C11 and actual inverse bounds into
the exact first-work cutoff requirements, without any third-jet estimate. -/
namespace ColdStartV13.ClockFirstWorkFromCaps
open Filter MeasureTheory Set
open ColdStartV13.ClockC11 ColdStartV13.ClockInverseCaps ColdStartV13.ClockScoreTestGrowth
open ColdStartV13.ClockCorrectedPair ColdStartV13.ClockWeightedSkew
open scoped ContDiff NNReal
noncomputable section
variable {B ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] [Fintype ι]

omit [MeasurableSpace B] [BorelSpace B] in
theorem corrected_test_gradient_from_caps (Φ : B→B) (V U W : B→ℝ)
    (hCap : Cap Φ) (hΦ : ContDiff ℝ 2 Φ)
    (hInv : ∀ z, (fderiv ℝ Φ z).IsInvertible) (hPos : ∀ z,0<(fderiv ℝ Φ z).det)
    {J₀ : NNReal} (hJ : ∀ z,‖inverseFibre Φ z‖≤J₀)
    (hV : Differentiable ℝ V) (hU : Differentiable ℝ U) (hW : Differentiable ℝ W)
    {K : ℝ} (hK : 0≤K)
    (hU₁ : ∀ z,‖fderiv ℝ U z‖≤K*(1+‖z‖)) (hW₁ : ∀ z,‖fderiv ℝ W z‖≤K*(1+‖z‖)) :
    ∃ C : ℝ,0≤C ∧ ∀ z,‖fderiv ℝ (scoreTest Φ V U W) z‖≤C*(1+‖z‖) := by
  obtain ⟨hD,⟨L,hL⟩,⟨S,hS⟩⟩ := hCap
  have hUnits (z : B) : IsUnit (fderiv ℝ Φ z) := by
    obtain ⟨e,h⟩ := hInv z
    refine ⟨⟨e,e.symm,by ext; simp,by ext; simp⟩,h⟩
  let M := inverseFibre Φ
  have hLipM : LipschitzWith (J₀^2*S) M := bounded_units_inverse_lipschitz hS hUnits hJ
  have hMd : Differentiable ℝ M := fun z => inverseFibre_differentiableAt hΦ.contDiffAt (hInv z)
  let P := (J₀:ℝ)^2*(S:ℝ)
  have hP : 0≤P := by unfold P; positivity
  let C := ‖Φ 0‖+(L:ℝ)+K+(J₀:ℝ)+P
  have hLC : (L:ℝ)≤C := by
    unfold C
    linarith only [norm_nonneg (Φ 0),hK,J₀.coe_nonneg,hP]
  have hKC : K≤C := by
    unfold C
    linarith only [norm_nonneg (Φ 0),L.coe_nonneg,J₀.coe_nonneg,hP]
  have hJC : (J₀:ℝ)≤C := by
    unfold C
    linarith only [norm_nonneg (Φ 0),L.coe_nonneg,hK,hP]
  have hJDC : ((J₀^2*S:NNReal):ℝ)≤C := by
    rw [NNReal.coe_mul,NNReal.coe_pow]
    change P≤C
    unfold C
    linarith only [norm_nonneg (Φ 0),L.coe_nonneg,hK,J₀.coe_nonneg]
  have hφ (z : B) : ‖Φ z‖≤C*(1+‖z‖) := by
    have h := hL.norm_sub_le z 0
    rw [sub_zero] at h
    have hb := (norm_le_norm_sub_add (Φ z) (Φ 0)).trans (add_le_add h le_rfl)
    have h0 : ‖Φ 0‖≤C := by
      unfold C
      linarith only [L.coe_nonneg,hK,J₀.coe_nonneg,hP]
    exact hb.trans ((add_le_add (mul_le_mul_of_nonneg_right hLC (norm_nonneg _)) h0).trans_eq (by ring))
  exact corrected_test_gradient_bound Φ V U W hΦ hInv hPos hV hU hW (by unfold C; positivity)
    hφ (fun z => ((hD z).hasFDerivAt.le_of_lipschitz hL).trans hLC)
    (fun z => (hJ z).trans hJC)
    (fun z => ((hMd z).hasFDerivAt.le_of_lipschitz hLipM).trans hJDC)
    (fun z => (hU₁ z).trans (mul_le_mul_of_nonneg_right hKC (by positivity)))
    (fun z => (hW₁ z).trans (mul_le_mul_of_nonneg_right hKC (by positivity)))

omit [MeasurableSpace B] [BorelSpace B] [CompleteSpace B] [FiniteDimensional ℝ B] in
theorem skewVelocity_continuous (b : Module.Basis ι ℝ B) (U : B→ℝ) (K : B→B→L[ℝ]B)
    (hU : ContDiff ℝ 1 U) (hK : ContDiff ℝ 1 K) :
    Continuous (skewVelocity b U K) := by
  unfold skewVelocity
  apply continuous_finsetSum
  intro i _
  refine (((hU.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul
    (hK.continuous.clm_apply continuous_const)).sub ?_
  exact ((hK.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const

end
end ColdStartV13.ClockFirstWorkFromCaps
