import ColdStartV13.VisitTerminalBetaRawRowHaarDensity
import ColdStartV13.VisitTerminalBetaNormalizedMass

namespace ColdStartV13.VisitTerminalBetaHaarMarginal
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalBetaGaussianJet (center var varDeriv rate weight)
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density)
noncomputable section

variable {S A E : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The physical normalized beta marginal and its literal derivative
belong to *one* Haar density law. Both the exact measure identity and
the pointwise time derivative consume the same old unnormalized
source first moment; there is no extra integrable-slice hypothesis. -/
theorem actual (ν : Measure S) (m : Measure A) [SFinite m]
    (f : S×A→ℝ) (hf : Measurable f) (hf₀ : ∀ x,0≤f x)
    (Z : A→E×E) (hZ : Measurable Z)
    (hF : ∀s,Integrable (fun y=>(1+‖Z y‖)*|f (s,y)|) m)
    (χ : ℝ) {b : ℝ} (hb : b≠0) (hv : 0<var χ b) :
    let k : ℝ := -(Module.finrank ℝ E : ℝ)/2
    let C := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
    let T := fun z : (S×A)×E=>(z.1.1,center (Z z.1.2) b+sqrt (var χ b) • z.2)
    let P := (densityLaw (ν.prod m) f).prod (stdGaussian E)
    let F := fun t (w : S×E)=>∫ y,density k C χ t (Z y) w.2*f (w.1,y) ∂m
    let D := fun (w : S×E)=>∫ y,density k C χ b (Z y) w.2*
      (rate χ b (Z y) w.2+k*varDeriv χ b/(var χ b))*f (w.1,y) ∂m
    P.map T=densityLaw (ν.prod (volume : Measure E)) (F b) ∧
      ∀ w,HasDerivAt (fun t=>F t w) (D w) b := by
  intro k C T P F D
  have hInt (w : S×E) : Integrable (fun y=>f (w.1,y)*density k C χ b (Z y) w.2) m := by
    have hm := (VisitTerminalBetaGaussianMass.data m Z hZ
      (fun y=>f (w.1,y)) (hf.comp measurable_prodMk_left) (hF w.1) χ hb hv w.2).1
    exact (hm.const_mul (C*(var χ b)^k)).congr
      (ae_of_all _ (fun y=>by unfold density; ring))
  refine ⟨?_,?_⟩
  · have h := VisitTerminalBetaRawRowHaarDensity.actual ν m f hf hf₀ Z hZ χ b hv hInt
    convert h using 1
    apply congrArg (densityLaw (ν.prod (volume : Measure E)))
    funext w
    apply integral_congr_ae
    exact ae_of_all _ (fun y=>mul_comm _ _)
  · intro w
    exact VisitTerminalBetaNormalizedMass.actual m Z hZ (fun y=>f (w.1,y))
      (hf.comp measurable_prodMk_left) (hF w.1) k C χ hb hv w.2

end
end ColdStartV13.VisitTerminalBetaHaarMarginal
#print axioms ColdStartV13.VisitTerminalBetaHaarMarginal.actual
