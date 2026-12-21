import ColdStartV13.VisitTerminalBetaTameHaarMarginal
import ColdStartV13.VisitTerminalBetaProjectedTameDomain
import ColdStartV13.VisitTerminalBetaProjectedContinuity
import ColdStartV13.VisitTerminalBetaEntropyAbsoluteDomain
import ColdStartV13.VisitTerminalBetaEntropyDCT

namespace ColdStartV13.VisitTerminalBetaHaarEntropyClock
open Real Filter MeasureTheory ProbabilityTheory InformationTheory Set
open ColdStartV13.RelativeDeBruijn (densityLaw logRatio)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitTerminalBetaGaussianJet (center var rate varDeriv)
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open scoped Topology ENNReal
noncomputable section
variable {S A E : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Actual beta derivative of the normalized physical observation's
relative entropy against its stationary reference. All absolute
differentiation and finite-density hypotheses follow from the old
Tame input and true Gaussian affine row. The velocity representation
of this exact tangent is the separate signed weak comparison. -/
theorem actual (ν : Measure S) [ν.IsAddHaarMeasure] (hν : HasGaussianMass ν)
    (f : S×A→ℝ) (hf : TameRatio f 1) (Z : A→L[ℝ](E×E))
    (g : S×E→ℝ) (hg : TameRatio g 1) (χ : ℝ) {b : ℝ} (hb : b≠0)
    (hv : 0<var χ b) :
    let k : ℝ := -(Module.finrank ℝ E : ℝ)/2
    let C := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
    let m := ν.prod (volume : Measure E)
    let P := (densityLaw (ν.prod (volume : Measure A)) f).prod (stdGaussian E)
    let T := fun t (z : (S×A)×E)=>(z.1.1,center (Z z.1.2) t+sqrt (var χ t) • z.2)
    let F := fun t (w : S×E)=>∫ y,f (w.1,y)*density k C χ t (Z y) w.2 ∂(volume : Measure A)
    let Df := fun t (w : S×E)=>∫ y,(f (w.1,y)*density k C χ t (Z y) w.2)*
      (rate χ t (Z y) w.2+k*varDeriv χ t/(var χ t)) ∂(volume : Measure A)
    (klDiv (P.map (T b)) (densityLaw m g)≠⊤) ∧
      HasDerivAt (fun t=>(klDiv (P.map (T t)) (densityLaw m g)).toReal)
        (∫ w,Df b w*logRatio (F b) g w ∂m) b := by
  intro k C m P T F Df
  have hC : 0<C := by dsimp [C];positivity
  have hM : HasGaussianMass m :=
    VisitTerminalBetaGaussianMassMeasure.prod ν volume hν VisitTerminalBetaGaussianMassMeasure.haar
  let : m.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ν (volume : Measure E)
  obtain ⟨D,hD,U,L,H,a,d,hU,hL,hH,ha,hd,hDomain⟩ :=
    VisitTerminalBetaProjectedTameDomain.actual f hf Z k C χ hC hb hv
  obtain ⟨J,hJ,hContinuity⟩ := VisitTerminalBetaProjectedContinuity.actual f hf Z k C χ hC hb hv
  obtain ⟨hgC,Ug,Lg,ag,bg,G,hUg,hLg,hag,hbg,_,hgUp,hgLo,_⟩ := hg
  let W := D∩J
  have hW : W∈𝓝 b := inter_mem hD hJ
  have hF (t : ℝ) (ht : t∈W) : Continuous (F t) := (hContinuity t ht.2).1
  have hDF (t : ℝ) (ht : t∈W) : Continuous (Df t) := (hContinuity t ht.2).2
  have hG (x : S×E) : Lg*exp (-bg*‖x‖^2)≤g x ∧ g x≤Ug*exp (-ag*‖x‖^2) := ⟨hgLo x,hgUp x⟩
  obtain ⟨hgp,hgI,hFin,B,hB,hBound⟩ := VisitTerminalBetaEntropyAbsoluteDomain.actual
    m hM F Df g W hF hgC.continuous hL hU hH ha hd hLg hUg hag hbg
    (fun t ht x=>(hDomain t ht.1).2.2 x) hG
  have hF₁ (t : ℝ) (w : S×E) :
      (∫ y,density k C χ t (Z y) w.2*f (w.1,y) ∂(volume : Measure A))=F t w := by
    apply integral_congr_ae
    exact ae_of_all _ (fun y=>mul_comm _ _)
  have hF₂ (t : ℝ) (w : S×E) :
      (∫ y,density k C χ t (Z y) w.2*
        (rate χ t (Z y) w.2+k*varDeriv χ t/(var χ t))*f (w.1,y) ∂(volume : Measure A))=Df t w := by
    apply integral_congr_ae
    exact ae_of_all _ (fun y=>by dsimp only [Df]; ring)
  have hL (t : ℝ) (ht : t∈W) :
      P.map (T t)=densityLaw m (F t) ∧ ∀ x,HasDerivAt (fun q=>F q x) (Df t x) t := by
    have ha := VisitTerminalBetaTameHaarMarginal.actual ν f hf Z χ
      (hDomain t ht.1).1 (hDomain t ht.1).2.1
    change (_=densityLaw m (fun w=>∫y,density k C χ t (Z y) w.2*f (w.1,y) ∂(volume : Measure A))) ∧ _ at ha
    refine ⟨ha.1.trans (congrArg (densityLaw m) (funext (hF₁ t))),?_⟩
    intro x
    have h := (ha.2 x).congr_deriv (hF₂ t x)
    exact h.congr_of_eventuallyEq (Eventually.of_forall (fun q=>(hF₁ q x).symm))
  have hbW : b∈W := mem_of_mem_nhds hW
  have hClock := VisitTerminalBetaEntropyDCT.actual m F Df g hgC.continuous hgp hgI hW hF
    (fun t ht=>(hFin t ht).1) (fun t ht=>(hFin t ht).2.1) (hFin b hbW).2.2
    (hDF b hbW).measurable B hB (fun x t ht=>(hL t ht).2 x)
    (ae_of_all _ (fun x t ht=>hBound x t ht))
  refine ⟨?_,?_⟩
  · rw [(hL b hbW).1]
    exact ColdStartV13.RelativeDeBruijn.klDiv_densityLaw_finite m (F b) g
      (hF b hbW) hgC.continuous (hFin b hbW).1 hgp
      (hFin b hbW).2.1 hgI (hFin b hbW).2.2
  · apply hClock.congr_of_eventuallyEq
    filter_upwards [hW] with t ht
    rw [(hL t ht).1]

end
end ColdStartV13.VisitTerminalBetaHaarEntropyClock
#print axioms ColdStartV13.VisitTerminalBetaHaarEntropyClock.actual
