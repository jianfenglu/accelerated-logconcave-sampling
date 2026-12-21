import ColdStartV13.VisitTerminalBetaHaarMarginal
import ColdStartV13.VisitTerminalBetaOriginalFibreMoment

namespace ColdStartV13.VisitTerminalBetaTameHaarMarginal
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitTerminalBetaGaussianJet (center var varDeriv rate)
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density)
noncomputable section
variable {S A E : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [MeasurableSpace S] [BorelSpace S]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The original old companion likelihood on its literal physical
Haar complement is enough to identify and differentiate the moving
normalized beta marginal. No input conditional moment or arbitrary
conditional density version occurs. -/
theorem actual (ν : Measure S) (f : S×A→ℝ) (hf : TameRatio f 1)
    (Z : A→L[ℝ](E×E)) (χ : ℝ) {b : ℝ} (hb : b≠0) (hv : 0<var χ b) :
    let k : ℝ := -(Module.finrank ℝ E : ℝ)/2
    let C := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
    let T := fun z : (S×A)×E=>(z.1.1,center (Z z.1.2) b+sqrt (var χ b) • z.2)
    let P := (densityLaw (ν.prod (volume : Measure A)) f).prod (stdGaussian E)
    let F := fun t (w : S×E)=>∫ y,density k C χ t (Z y) w.2*f (w.1,y) ∂(volume : Measure A)
    let D := fun (w : S×E)=>∫ y,density k C χ b (Z y) w.2*
      (rate χ b (Z y) w.2+k*varDeriv χ b/(var χ b))*f (w.1,y) ∂(volume : Measure A)
    P.map T=densityLaw (ν.prod (volume : Measure E)) (F b) ∧
      ∀ w,HasDerivAt (fun t=>F t w) (D w) b := by
  have hF : ∀s,Integrable (fun y=>(1+‖Z y‖)*|f (s,y)|) volume :=
    VisitTerminalBetaOriginalFibreMoment.actual f hf Z
  have hC := hf.1.continuous
  obtain ⟨_,_,L,_,d,_,_,hL,_,_,_,_,hLo,_⟩ := hf
  have hp (x : S×A) : 0≤f x := (mul_pos hL (exp_pos _)).le.trans (hLo x)
  exact VisitTerminalBetaHaarMarginal.actual ν volume f hC.measurable hp Z Z.continuous.measurable hF χ hb hv
end
end ColdStartV13.VisitTerminalBetaTameHaarMarginal
#print axioms ColdStartV13.VisitTerminalBetaTameHaarMarginal.actual
