import ColdStartV13.VisitTerminalRefreshObservation
import ColdStartV13.ComparisonMomentStep

namespace ColdStartV13.VisitTerminalRefreshPhysicalNoise
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.ComparisonMomentStep ColdStartV13.VisitObservedPhaseWhite
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem clock_coefficients {ξ : ℝ} (hξ : 0≤ξ) :
    let α := exp (-(log (1+ξ)/2))
    α=(sqrt (1+ξ))⁻¹ ∧ sqrt (1-α^2)=(sqrt (1+ξ))⁻¹*sqrt ξ := by
  intro α
  have hx : 0<1+ξ := by linarith
  have hy : 0<sqrt (1+ξ) := sqrt_pos.mpr hx
  have h₀ : α^2=(1+ξ)⁻¹ := by
    dsimp only [α]
    rw [pow_two,←exp_add,show -(log (1+ξ)/2)+ -(log (1+ξ)/2) = -log (1+ξ) by ring,
      exp_neg,exp_log hx]
  have h₁ : ((sqrt (1+ξ))⁻¹)^2=(1+ξ)⁻¹ := by rw [inv_pow,sq_sqrt hx.le]
  have hα : α=(sqrt (1+ξ))⁻¹ :=
    (sq_eq_sq₀ (exp_pos _).le (inv_nonneg.mpr hy.le)).mp (h₀.trans h₁.symm)
  have hσ : (1-(1+ξ)⁻¹)=ξ/(1+ξ) := by field_simp [hx.ne']; ring
  refine ⟨hα,?_⟩
  apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg (inv_nonneg.mpr hy.le) (sqrt_nonneg _))).mp
  rw [h₀,hσ,sq_sqrt (div_nonneg hξ hx.le),mul_pow,h₁,sq_sqrt hξ,div_eq_inv_mul]

/-- The exact terminal noisy comparison transition performs this same
OU time on momentum after its position-only noise. No surrogate
terminal law or different ordering of the retained x is used. -/
theorem actual (P0 : Measure (E×E)) [IsProbabilityMeasure P0] (b : ℝ) {ξ : ℝ} (hξ : 0≤ξ) :
    let α := exp (-(log (1+ξ)/2))
    momentumObservedLaw (noisyPhase P0 b 0) α (sqrt (1-α^2)) = noisyPhase P0 b ξ := by
  intro α
  let γ := stdGaussian E
  let X := fun z : (E×E)×E => (z.1.1+b • z.2,z.1.2)
  have hX : Measurable X := by unfold X; fun_prop
  have hφ : (physicalNoises (E:=E) b 0) = X ∘ Prod.map id Prod.fst := by
    funext z
    simp [physicalNoises,X]
  have hpre : noisyPhase P0 b 0 = (P0.prod γ).map X := by
    unfold noisyPhase
    rw [hφ,← Measure.map_map hX (measurable_id.prodMap measurable_fst),
      ← Measure.map_prod_map _ _ measurable_id measurable_fst,
      Measure.map_id,measurePreserving_fst.map_eq]
  let R := observeMomentum (E:=E) α (sqrt (1-α^2))
  have hR : Measurable R := by unfold R observeMomentum; fun_prop
  let A : ((E×E)×E)×E ≃ᵐ (E×E)×(E×E) := MeasurableEquiv.prodAssoc
  have hA := (measurePreserving_prodAssoc P0 γ γ).map_eq
  have hProd := Measure.map_prod_map (P0.prod γ) γ hX measurable_id
  rw [Measure.map_id] at hProd
  have hPoint : R ∘ Prod.map X id = physicalNoises b ξ ∘ A := by
    funext z
    refine Prod.ext ?_ ?_
    · rfl
    · change α • z.1.1.2+sqrt (1-α^2) • z.2 =
        (sqrt (1+ξ))⁻¹ • (z.1.1.2+sqrt ξ • z.2)
      obtain ⟨ha,hs⟩ := clock_coefficients hξ
      change α=(sqrt (1+ξ))⁻¹ at ha
      change sqrt (1-α^2)=(sqrt (1+ξ))⁻¹*sqrt ξ at hs
      rw [hs,ha,smul_add,smul_smul]
  rw [hpre]
  change (((P0.prod γ).map X).prod γ).map R=(P0.prod (γ.prod γ)).map (physicalNoises b ξ)
  obtain ⟨_,hF⟩ := physicalNoises_lipschitz (E:=E) b ξ
  rw [hProd,Measure.map_map hR (hX.prodMap measurable_id),hPoint,
    ←Measure.map_map hF.continuous.measurable A.measurable]
  exact congrArg (fun μ => μ.map (physicalNoises b ξ)) hA

end
end ColdStartV13.VisitTerminalRefreshPhysicalNoise
#print axioms ColdStartV13.VisitTerminalRefreshPhysicalNoise.actual
