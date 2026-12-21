import ColdStartV13.VisitTerminalBetaEntropySamePhysicalLaw
import ColdStartV13.VisitTerminalBetaSignedHaarLogTests
import ColdStartV13.VisitTerminalBetaObservedSignedLog

namespace ColdStartV13.VisitTerminalBetaHaarClockPairing
open Real MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitTerminalBetaGaussianJet (var varDeriv rate center)
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw logRatio)
open ColdStartV13.VisitTerminalBetaMomentumRieszPort (col score)
open scoped ENNReal
noncomputable section
variable {A H Y E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Actual entropy derivative of the same retained moving β law,
tested against its original conditional physical velocity and
original momentum score. The law, normalized signed tangent, and
native compact equation must be the same exact witness. The
noncompact log integrals are discharged from the true old Tame
witness and stationary reference, rather than assumed. -/
theorem actual (P : Measure A) (T : ℝ→A→Y×E) (ν : Measure Y)
    [ν.IsAddHaarMeasure] (hν : HasGaussianMass ν)
    (g : Y×H→ℝ) (hg : TameRatio g 1) (R : H→L[ℝ](E×E))
    (q : Y×E→ℝ) (hq : TameRatio q 1) (χ : ℝ) {b : ℝ} (hb : b≠0)
    (hv : 0<var χ b) (hT : Measurable (T b)) (Z : A→E) (hZ : MemLp Z 2 P) :
    let k : ℝ := -(Module.finrank ℝ E : ℝ)/2
    let C := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
    let m := ν.prod (volume : Measure E)
    let F := fun t (w : Y×E)=>∫ y,density k C χ t (R y) w.2*g (w.1,y) ∂volume
    let δ := fun t (w : Y×E)=>∫ y,density k C χ t (R y) w.2*
      (rate χ t (R y) w.2+k*varDeriv χ t/(var χ t))*g (w.1,y) ∂volume
    let L := logRatio (F b) q
    (∀t:ℝ,t≠0→0<var χ t → P.map (T t)=densityLaw m (F t)) →
    ContDiff ℝ 2 L → MemLp (score L) 2 (densityLaw m (F b)) →
    (∀φ : Y×E→ℝ,ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫x,φ x*δ b x ∂m)=(∫x,fderiv ℝ φ (T b x)
        (col (P[Z|(inferInstance : MeasurableSpace (Y×E)).comap (T b)] x)) ∂P)) →
    klDiv (P.map (T b)) (densityLaw m q)≠⊤ ∧
      HasDerivAt (fun t=>(klDiv (P.map (T t)) (densityLaw m q)).toReal)
        (∫x,inner ℝ (score L (T b x))
          (P[Z|(inferInstance : MeasurableSpace (Y×E)).comap (T b)] x) ∂P) b := by
  intro k C m F δ L hLaw hL hScore hWeak
  have hM : HasGaussianMass m := VisitTerminalBetaGaussianMassMeasure.prod _ _
    hν VisitTerminalBetaGaussianMassMeasure.haar
  have hC : 0<C := by dsimp [C]; positivity
  obtain ⟨hF,hδ,hP,hLog,hI⟩ := VisitTerminalBetaSignedHaarLogTests.actual
    m hM g hg R q hq k C χ hC hb hv
  have hV := VisitTerminalBetaObservedSignedLog.actual P m (T b) hT (F b) (δ b) L
    hF.measurable (fun x=>(hP x).le) hδ.measurable hL (hLaw b hb hv) Z hZ hLog hScore hI hWeak
  obtain ⟨hFin,hRate⟩ := VisitTerminalBetaEntropySamePhysicalLaw.actual P T ν hν g hg R q hq χ hb hv hLaw
  refine ⟨hFin,hRate.congr_deriv ?_⟩
  have hSwap : (∫x,δ b x*L x ∂m)=∫x,L x*δ b x ∂m :=
    integral_congr_ae (ae_of_all _ (fun _=>mul_comm _ _))
  exact hSwap.trans hV

end
end ColdStartV13.VisitTerminalBetaHaarClockPairing
#print axioms ColdStartV13.VisitTerminalBetaHaarClockPairing.actual
