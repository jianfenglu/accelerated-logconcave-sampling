import ColdStartV13.VisitTerminalBetaHaarEntropyClock

namespace ColdStartV13.VisitTerminalBetaEntropySamePhysicalLaw
open Real Filter MeasureTheory ProbabilityTheory InformationTheory Set
open ColdStartV13.RelativeDeBruijn (densityLaw logRatio)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitTerminalBetaGaussianJet (center var varDeriv rate variance_derivative)
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open scoped Topology ENNReal
noncomputable section

variable {Tape S A E : Type*} [MeasurableSpace Tape]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Consume the original native scheduled Haar-law equality, without
replacing the original tape witness or requiring the old auxiliary
chart to be the same *function*. The entropy and derivative are on
exactly the original β-observed measures. -/
theorem actual (μ : Measure Tape) (T : ℝ→Tape→S×E)
    (ν : Measure S) [ν.IsAddHaarMeasure] (hν : HasGaussianMass ν)
    (f : S×A→ℝ) (hf : TameRatio f 1) (Z : A→L[ℝ](E×E))
    (g : S×E→ℝ) (hg : TameRatio g 1) (χ : ℝ) {b : ℝ} (hb : b≠0)
    (hv : 0<var χ b) :
    let k : ℝ := -(Module.finrank ℝ E : ℝ)/2
    let C := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
    let m := ν.prod (volume : Measure E)
    let F := fun t (w : S×E)=>∫ y,density k C χ t (Z y) w.2*f (w.1,y) ∂(volume : Measure A)
    let Df := fun t (w : S×E)=>∫ y,density k C χ t (Z y) w.2*
      (rate χ t (Z y) w.2+k*varDeriv χ t/(var χ t))*f (w.1,y) ∂(volume : Measure A)
    (∀t:ℝ,t≠0→0<var χ t→μ.map (T t)=densityLaw m (F t)) →
    (klDiv (μ.map (T b)) (densityLaw m g)≠⊤) ∧
      HasDerivAt (fun t=>(klDiv (μ.map (T t)) (densityLaw m g)).toReal)
        (∫ w,Df b w*logRatio (F b) g w ∂m) b := by
  intro k C m F Df hOrig
  let P := (densityLaw (ν.prod (volume : Measure A)) f).prod (stdGaussian E)
  let U := fun t (z : (S×A)×E)=>(z.1.1,center (Z z.1.2) t+sqrt (var χ t) • z.2)
  have hOld (t : ℝ) (ht : t≠0) (hV : 0<var χ t) :
      μ.map (T t)=P.map (U t) := (hOrig t ht hV).trans
    (VisitTerminalBetaTameHaarMarginal.actual ν f hf Z χ ht hV).1.symm
  obtain ⟨hn,hd⟩ := VisitTerminalBetaHaarEntropyClock.actual ν hν f hf Z g hg χ hb hv
  refine ⟨?_,?_⟩
  · rw [hOld b hb hv]
    exact hn
  · have hDF (w : S×E) :
        Df b w=(∫ y,(f (w.1,y)*density k C χ b (Z y) w.2)*
            (rate χ b (Z y) w.2+k*varDeriv χ b/(var χ b)) ∂(volume : Measure A)) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun _=>by dsimp only [Df];ring)
    have hF (w : S×E) :
        F b w=(∫ y,f (w.1,y)*density k C χ b (Z y) w.2 ∂(volume : Measure A)) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun _=>mul_comm _ _)
    have hFfun : F b=(fun w : S×E=>∫ y,f (w.1,y)*density k C χ b (Z y) w.2 ∂(volume : Measure A)) :=
      funext hF
    have hTime : (fun t=>(klDiv (μ.map (T t)) (densityLaw m g)).toReal) =ᶠ[𝓝 b]
        (fun t=>(klDiv (P.map (U t)) (densityLaw m g)).toReal) := by
      have hN : ∀ᶠ t : ℝ in 𝓝 b,t≠0 := isOpen_ne.mem_nhds hb
      have hV : ∀ᶠ t : ℝ in 𝓝 b,0<var χ t :=
        (variance_derivative χ hb).continuousAt.eventually (lt_mem_nhds hv)
      filter_upwards [hN,hV] with t ht hvt
      rw [hOld t ht hvt]
    apply (hd.congr_of_eventuallyEq hTime).congr_deriv
    apply integral_congr_ae
    refine ae_of_all _ (fun w=>?_ )
    change _=Df b w*logRatio (F b) g w
    rw [hDF w,hFfun]

end
end ColdStartV13.VisitTerminalBetaEntropySamePhysicalLaw
#print axioms ColdStartV13.VisitTerminalBetaEntropySamePhysicalLaw.actual
