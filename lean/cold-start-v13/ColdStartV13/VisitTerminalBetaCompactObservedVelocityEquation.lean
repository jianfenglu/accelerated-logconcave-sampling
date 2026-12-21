import ColdStartV13.VisitTerminalBetaObservedCEVelocity
import ColdStartV13.RelativeDeBruijn

namespace ColdStartV13.VisitTerminalBetaCompactObservedVelocityEquation
open MeasureTheory ContinuousLinearMap
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal
noncomputable section

variable {A X E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Move the exact raw compact weak test onto the same normalized
physical Haar law, through the genuine observed conditional velocity.
The signed density tangent is never replaced, and only the momentum
coordinate Q is loaded in the weak right side. -/
theorem actual (μ : Measure A) (T : A→X) (hT : Measurable T)
    (m : Measure X) (f δ : X→ℝ) (hf : Measurable f) (hp : ∀x,0≤f x)
    (hLaw : μ.map T=densityLaw m f) (z : A→E) (hz : MemLp z 2 μ)
    (Q : E→L[ℝ]X) :
    (∀φ:X→ℝ,ContDiff ℝ 2 φ → HasCompactSupport φ →
        (∫x,φ x*δ x ∂m)=(∫x,fderiv ℝ φ (T x)
          (Q (μ[z|(inferInstance : MeasurableSpace X).comap T] x)) ∂μ)) →
    ∃ V : X→E, StronglyMeasurable V ∧
      μ[z|(inferInstance : MeasurableSpace X).comap T]=V ∘ T ∧ MemLp V 2 (densityLaw m f) ∧
      ∀φ:X→ℝ,ContDiff ℝ 2 φ → HasCompactSupport φ →
        (∫x,φ x*δ x ∂m)=(∫x,f x*fderiv ℝ φ x (Q (V x)) ∂m) := by
  intro hRaw
  obtain ⟨V,hV,hEq,hLp⟩ := VisitTerminalBetaObservedCEVelocity.actual μ T hT z hz
  rw [hLaw] at hLp
  refine ⟨V,hV,hEq,hLp,?_⟩
  intro φ hφ hs
  let J := fun x=>fderiv ℝ φ x (Q (V x))
  let ev := fun y : (X→L[ℝ]ℝ)×X=>y.1 y.2
  have hEv : Continuous ev := continuous_fst.clm_apply continuous_snd
  have hJ : StronglyMeasurable J := hEv.comp_stronglyMeasurable
    ((hφ.continuous_fderiv (by norm_num)).stronglyMeasurable.prodMk
      (Q.continuous.comp_stronglyMeasurable hV))
  rw [hRaw φ hφ hs,hEq]
  change (∫x,J (T x) ∂μ)=_
  rw [←integral_map hT.aemeasurable hJ.aestronglyMeasurable,hLaw]
  unfold densityLaw
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    change (ENNReal.ofReal (f x)).toReal • J x=f x*J x
    rw [ENNReal.toReal_ofReal (hp x),smul_eq_mul])

end
end ColdStartV13.VisitTerminalBetaCompactObservedVelocityEquation
#print axioms ColdStartV13.VisitTerminalBetaCompactObservedVelocityEquation.actual
