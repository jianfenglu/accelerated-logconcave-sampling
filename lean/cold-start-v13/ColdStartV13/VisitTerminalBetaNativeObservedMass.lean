import ColdStartV13.VisitTerminalObservedImpulseEnvelope

namespace ColdStartV13.VisitTerminalBetaNativeObservedMass
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitTerminalObservedImpulseEnvelope (shear)
open ColdStartV13.HeatEquation (prefactor)
open scoped ContDiff
noncomputable section

variable {H V E : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace H] [BorelSpace H] [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual full positive observed Haar density is exactly the
original Gaussian-weight numerator of the fixed-N window, times one
positive Haar normalizer. In particular the true joint logarithmic
momentum score is unaffected by the side normalization. -/
theorem actual (ρ : Measure (H×V)) (m₀ : Measure (H×V)) [m₀.IsAddHaarMeasure]
    (m₁ : Measure (H×E)) [m₁.IsAddHaarMeasure]
    (p : H×V→ℝ) (hρ : ρ=densityLaw m₀ p) (hp : ContDiff ℝ ω p)
    (hpos : ∀x,0<p x) (ht : TameRatio p 1) (e : ℕ→ℕ)
    (hR : ∀k,∃C≥0,∀x,‖iteratedFDeriv ℝ k p x‖≤C*(1+‖x‖)^(e k)*p x)
    (C : H×V→L[ℝ]E) {σ : ℝ} (hσ : 0<σ) :
    ∃a>0, let F := fun x : H×E=>a*
        (∫k : V,p (x.1,k)*exp (-‖x.2-C (x.1,k)‖^2/(2*σ^2)))
      ((ρ.prod (stdGaussian E)).map (fun q=> (q.1.1,C q.1+σ • q.2)))=densityLaw m₁ F ∧
      ContDiff ℝ ∞ F ∧ (∀x,0<F x) ∧
      ∀k,∃D≥0,∃t:ℕ,∀x,‖iteratedFDeriv ℝ (k+1) (log ∘ F) x‖≤D*(1+‖x‖)^t := by
  let J := shear C σ hσ.ne'
  obtain ⟨c,hc,_,_,hLaw,_,_,hC,hP,hL⟩:=
    VisitTerminalObservedImpulseEnvelope.actual ρ m₀ m₁ p hρ hp hpos ht e hR C hσ
  let g := fun x : (H×E)×V=>pairDensity p (J.symm x)*c
  let F₀ := fun x : H×E=>∫k : V,g (x,k)
  let a := c*prefactor E 1
  let F := fun x : H×E=>a*(∫k : V,p (x.1,k)*exp (-‖x.2-C (x.1,k)‖^2/(2*σ^2)))
  have ha : 0<a := mul_pos hc (by unfold prefactor; positivity)
  have hEq : F₀=F := by
    funext x
    dsimp only [F₀,F]
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro k
    change p (x.1,k)*stdDensity (σ⁻¹ • (x.2-C (x.1,k)))*c =
      (c*prefactor E 1)*(p (x.1,k)*exp (-‖x.2-C (x.1,k)‖^2/(2*σ^2)))
    have hz : ‖σ⁻¹ • (x.2-C (x.1,k))‖^2/2 =
        ‖x.2-C (x.1,k)‖^2/(2*σ^2) := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),mul_pow,inv_pow]
      field_simp [hσ.ne']
    simp only [stdDensity,prefactor,mul_one,neg_div,hz]
    ring
  refine ⟨a,ha,?_⟩
  change ((ρ.prod (stdGaussian E)).map (fun q=> (q.1.1,C q.1+σ • q.2)))=densityLaw m₁ F ∧
    ContDiff ℝ ∞ F ∧ (∀x,0<F x) ∧
    ∀k,∃D≥0,∃t:ℕ,∀x,‖iteratedFDeriv ℝ (k+1) (log ∘ F) x‖≤D*(1+‖x‖)^t
  rw [←hEq]
  exact ⟨hLaw,hC,hP,hL⟩

end
end ColdStartV13.VisitTerminalBetaNativeObservedMass
#print axioms ColdStartV13.VisitTerminalBetaNativeObservedMass.actual
