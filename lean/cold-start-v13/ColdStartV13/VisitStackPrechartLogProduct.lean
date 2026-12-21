import ColdStartV13.VisitStackSmoothedPositionLogJet
import ColdStartV13.VisitStackBoundedJetLinear
import ColdStartV13.VisitComplementDensity

namespace ColdStartV13.VisitStackPrechartLogProduct
open Real Set MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.VisitStackSmoothedPositionLogJet ColdStartV13.VisitStackPolynomialLogTransport
open ColdStartV13.VisitStackBoundedJetLinear ColdStartV13.VisitStackFiniteJetEnvelope
open ColdStartV13.VisitComplementDensity ColdStartV13.HeatEquation
open scoped ContDiff NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def gaussConstant : ℝ := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E

def gaussLog (a : E) := log (gaussConstant (E:=E))-(1/2)*‖a‖^2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gaussLogAnalytic : ContDiff ℝ ω (gaussLog (E:=E)) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem stdDensity_exp_log (a : E) : stdDensity a=exp (gaussLog a) := by
  have hK : 0<gaussConstant (E:=E) := by unfold gaussConstant;positivity [Real.pi_pos]
  unfold gaussLog stdDensity
  rw [sub_eq_add_neg,exp_add,exp_log hK]
  change gaussConstant (E:=E)*exp (-‖a‖^2/2)=gaussConstant (E:=E)*exp (-((1/2)*‖a‖^2))
  congr 2
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem gaussLog_jet (n : ℕ) : PolyJets (gaussLog (E:=E)) n 1 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L : E→L[ℝ](E→L[ℝ]ℝ) := -(toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hDer : fderiv ℝ (gaussLog (E:=E))=L := by
    funext x
    have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1/2:ℝ)).const_sub
      (log (gaussConstant (E:=E)))
    change fderiv ℝ gaussLog x=_
    rw [show fderiv ℝ gaussLog x = _ from h.fderiv]
    change -((1/2:ℝ) • ((2:ℕ) • innerSL ℝ x))= -(innerSL ℝ x)
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    norm_num
  obtain ⟨B,hB,hBL⟩ := linear L n
  let C := 1+‖L‖+B
  refine ⟨C,by dsimp [C];linarith [norm_nonneg L],?_⟩
  intro k hk hkn x
  rw [pow_one]
  cases k with
  | zero => omega
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv,hDer]
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have hLC : ‖L‖≤C := by dsimp [C];linarith
      exact (L.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hLC (norm_nonneg x)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by dsimp [C];positivity)))
    | succ k =>
      have hBC : B≤C := by dsimp [C];linarith [norm_nonneg L]
      exact (hBL (k+1) (by omega) (by omega) x).trans
        (hBC.trans (le_mul_of_one_le_right (by dsimp [C];positivity) (by linarith [norm_nonneg x])))

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Exact pre-chart heat density times the full standardized Gaussian
tape: all positive derivatives of its logarithm have at most linear
growth. This is the original input to the terminal native chart. -/
theorem actual_prechart (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ univ F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z=>exp (-F z)) volume) {r : ℝ} (hr : 0<r) (n : ℕ) :
    let g : V ι×E→ℝ := fun z=>-smoothedPotential (gibbs F) r z.1+gaussLog z.2
    ContDiff ℝ ω g ∧ PolyJets g n 1 ∧
      ∀ z,exp (g z)=density (gibbs F) (r^2) z.1*stdDensity z.2 := by
  intro g
  let P := -smoothedPotential (gibbs F) r
  let A : V ι×E→L[ℝ]V ι := ContinuousLinearMap.fst ℝ (V ι) E
  let B : V ι×E→L[ℝ]E := ContinuousLinearMap.snd ℝ (V ι) E
  obtain ⟨hP,hPJ⟩ := actual_position_log F ha hF hcv hL hZ hr n
  have hX := hP.comp A.contDiff
  have hY := (gaussLogAnalytic (E:=E)).comp B.contDiff
  obtain ⟨C,hC,hCJ⟩ := poly_comp P A hP A.contDiff hPJ (linear A n) A.lipschitzWith
  obtain ⟨D,hD,hDJ⟩ := poly_comp gaussLog B gaussLogAnalytic B.contDiff (gaussLog_jet n)
    (linear B n) B.lipschitzWith
  refine ⟨hX.add hY,⟨C+D,by linarith,?_⟩,?_⟩
  · intro j hj hjn x
    change ‖iteratedFDeriv ℝ j ((P ∘ A)+(gaussLog ∘ B)) x‖≤_
    rw [iteratedFDeriv_add (hX.of_le (by simp)) (hY.of_le (by simp)),add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hCJ j hj hjn x) (hDJ j hj hjn x))
  · intro z
    change exp (P z.1+gaussLog z.2)=_
    rw [Real.exp_add,←stdDensity_exp_log]
    congr 1
    let _ : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
    have eq : (((sqrt (2*Real.pi*r^2))⁻¹)^Module.finrank ℝ (V ι))*
        ∫ y,exp (-‖z.1-y‖^2/(2*r^2)) ∂gibbs F = density (gibbs F) (r^2) z.1 := by
      unfold HeatEquation.density HeatEquation.prefactor HeatEquation.normalizer HeatEquation.weight
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by
        change exp (-‖z.1-y‖^2/(2*r^2))=exp (-‖y-z.1‖^2/(2*r^2))
        rw [norm_sub_rev z.1 y]
    change exp (- -log ((((sqrt (2*Real.pi*r^2))⁻¹)^Module.finrank ℝ (V ι))*
        ∫ y,exp (-‖z.1-y‖^2/(2*r^2)) ∂gibbs F)) = _
    rw [neg_neg,eq,exp_log ((gaussian_density_contDiff_pos (gibbs F) (sq_pos_of_pos hr)).2 z.1)]

#print axioms actual_prechart
end
end
end ColdStartV13.VisitStackPrechartLogProduct
