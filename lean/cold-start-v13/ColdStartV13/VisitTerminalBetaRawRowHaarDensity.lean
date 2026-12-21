import ColdStartV13.VisitTerminalBetaRawRowMassTest
import Mathlib.MeasureTheory.Integral.Prod

namespace ColdStartV13.VisitTerminalBetaRawRowHaarDensity
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density positive)
open ColdStartV13.VisitTerminalBetaGaussianJet (center var weight)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal
noncomputable section

variable {S A E : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Expose the literal normalized moving marginal as Haar density.
The only input is the integrability of the old positive Gaussian
product at fixed retained coordinates, obtained from its actual
Gaussian envelope (not from quantitative conditional moments). -/
theorem actual (ν : Measure S) (m : Measure A) [SFinite m]
    (f : S×A→ℝ) (hf : Measurable f) (hf₀ : ∀ x,0≤f x)
    (Z : A→E×E) (hZ : Measurable Z) (χ b : ℝ) (hv : 0<var χ b) :
    let k : ℝ := -(Module.finrank ℝ E : ℝ)/2
    let C := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
    let T := fun z : (S×A)×E=>(z.1.1,center (Z z.1.2) b+sqrt (var χ b) • z.2)
    let P := (densityLaw (ν.prod m) f).prod (stdGaussian E)
    let G := fun (w : S×E) y=>f (w.1,y)*density k C χ b (Z y) w.2
    (∀w,Integrable (G w) m) →
      P.map T=densityLaw (ν.prod (volume : Measure E)) (fun w=>∫ y,G w y ∂m) := by
  intro k C T P G hI
  have hC : 0<C := by dsimp [C]; positivity
  have hG₀ (w : S×E) (y : A) : 0≤G w y :=
    mul_nonneg (hf₀ _) (positive k C χ b hC hv (Z y) w.2).le
  have hG (z : (S×E)×A) : G z.1 z.2=
      f (z.1.1,z.2)*(C*(var χ b)^k*exp (-‖center (Z z.2) b-z.1.2‖^2/(2*var χ b))) := rfl
  have hGm : Measurable (fun z : (S×E)×A=>G z.1 z.2) := by
    have hz : Measurable (fun z : (S×E)×A=>Z z.2) := hZ.comp measurable_snd
    have hf' : Measurable (fun z : (S×E)×A=>f (z.1.1,z.2)) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    simp_rw [hG]
    dsimp [center,VisitTerminalBetaReadVelocity.row]
    fun_prop
  have hFm : Measurable (fun w : S×E=>∫ y,G w y ∂m) :=
    hGm.stronglyMeasurable.integral_prod_right'.measurable
  apply Measure.ext_of_lintegral _
  intro φ hφ
  rw [show (∫⁻ w,φ w ∂P.map T)=∫⁻ w,(∫⁻y,ENNReal.ofReal (G w y) ∂m)*φ w ∂ν.prod volume
    from VisitTerminalBetaRawRowMassTest.actual ν m f hf hf₀ Z hZ χ b hv φ hφ]
  unfold densityLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hFm.ennreal_ofReal hφ]
  apply lintegral_congr
  intro w
  change _=ENNReal.ofReal (∫ y,G w y ∂m)*φ w
  exact congrArg (fun v : ℝ≥0∞=>v*φ w)
    (ofReal_integral_eq_lintegral_ofReal (hI w) (ae_of_all _ (hG₀ w))).symm

end
end ColdStartV13.VisitTerminalBetaRawRowHaarDensity
#print axioms ColdStartV13.VisitTerminalBetaRawRowHaarDensity.actual
