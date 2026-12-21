import ColdStartV13.VisitTerminalBetaCompactObservedVelocityEquation
import ColdStartV13.VisitTerminalBetaMomentumRieszPort
import ColdStartV13.VisitTerminalBetaEntropyMomentumPayoffL2
import ColdStartV13.VisitTerminalBetaWeakLogCutoff

namespace ColdStartV13.VisitTerminalBetaObservedSignedLog
open MeasureTheory ContinuousLinearMap
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalBetaMomentumRieszPort (col score)
open scoped ENNReal
noncomputable section

variable {A X E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- The same signed physical Haar tangent paired with the full
relative log is exactly the original raw conditional velocity
paired with the original physical momentum score. The noncompact
test only charges the momentum component; Y,N and the raw law
never change. -/
theorem actual (P : Measure A) (m : Measure (X×E)) (T : A→X×E) (hT : Measurable T)
    (f δ L : X×E→ℝ) (hf : Measurable f) (hf₀ : ∀x,0≤f x)
    (hδ : Measurable δ) (hL : ContDiff ℝ 2 L)
    (hLaw : P.map T=densityLaw m f) (Z : A→E) (hZ : MemLp Z 2 P)
    (hLog : MemLp L 2 (densityLaw m f)) (hScore : MemLp (score L) 2 (densityLaw m f))
    (hI : Integrable (fun x=>L x*δ x) m)
    (hW : ∀φ:X×E→ℝ,ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫x,φ x*δ x ∂m)=(∫x,fderiv ℝ φ (T x)
        (col (P[Z|(inferInstance : MeasurableSpace (X×E)).comap T] x)) ∂P)) :
    (∫x,L x*δ x ∂m)=(∫x,inner ℝ (score L (T x))
      (P[Z|(inferInstance : MeasurableSpace (X×E)).comap T] x) ∂P) := by
  obtain ⟨V,hV,hCE,hV2,hWeak⟩ := VisitTerminalBetaCompactObservedVelocityEquation.actual
    P T hT m f δ hf hf₀ hLaw Z hZ col hW
  have hDir := VisitTerminalBetaMomentumRieszPort.L2 (densityLaw m f) L hScore
  obtain ⟨hPair,hProd⟩ := VisitTerminalBetaEntropyMomentumPayoffL2.actual
    m f L col V hf hf₀ hV2 hLog hDir
  have hL2 := VisitTerminalBetaWeakLogCutoff.actual m f δ L (col ∘ V) hf hδ
    (col.continuous.comp_stronglyMeasurable hV) hL hWeak hI hPair hProd
  rw [hL2,hCE]
  let J := fun x=>inner ℝ (score L x) (V x)
  have hmJ : AEStronglyMeasurable J (P.map T) := by
    rw [hLaw]
    exact hScore.aestronglyMeasurable.inner hV2.aestronglyMeasurable
  change (∫x,f x*fderiv ℝ L x (col (V x)) ∂m)=(∫x,J (T x) ∂P)
  rw [←integral_map hT.aemeasurable hmJ,hLaw]
  unfold densityLaw
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    change f x*fderiv ℝ L x (col (V x))=(ENNReal.ofReal (f x)).toReal • J x
    simp only [ENNReal.toReal_ofReal (hf₀ x),smul_eq_mul,
      VisitTerminalBetaMomentumRieszPort.derivative,J])

end
end ColdStartV13.VisitTerminalBetaObservedSignedLog
#print axioms ColdStartV13.VisitTerminalBetaObservedSignedLog.actual
