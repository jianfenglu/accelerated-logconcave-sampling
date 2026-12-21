import ColdStartV13.VisitActualSourceScoreFourth

/-! Fourth moment of the actual absolute momentum score, after the two
physical increments and before transporting by the comparison map.
The conditional latent momentum is scaled by the true OU coefficient and
the retained variable is the already heat-refreshed position. -/
namespace ColdStartV13.VisitActualSourceMomentumFourth
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.ComparisonMomentStep ColdStartV13.TwoNoiseScoreLaws
open ColdStartV13.HeatNoiseScore ColdStartV13.RetainedHeatNoiseScore
open ColdStartV13.VisitActualSourceScoreFourth ColdStartV13.KineticSourcePhaseClock
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ExponentialSquareMoment ColdStartV13.PolynomialMoment
open ColdStartV13.HeatTail ColdStartV13.VisitOuterArithmetic
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section

def refreshVariance (ξ : ℝ) : ℝ := ξ/(1+ξ)

theorem refreshVariance_pos {ξ : ℝ} (hξ : 0 < ξ) :
    0 < refreshVariance ξ :=
  div_pos hξ (by positivity)

private theorem sqrt_refreshVariance {ξ : ℝ} (hξ : 0 < ξ) :
    Real.sqrt (refreshVariance ξ) = (Real.sqrt (1+ξ))⁻¹*Real.sqrt ξ := by
  rw [refreshVariance,Real.sqrt_div hξ.le,div_eq_mul_inv,mul_comm]

private theorem refresh_inv_fourth {ξ : ℝ} (hξ : 0 < ξ) :
    ((Real.sqrt (refreshVariance ξ))⁻¹)^4 = ((1+ξ)/ξ)^2 := by
  calc
    _ = (((Real.sqrt (refreshVariance ξ))⁻¹)^2)^2 := by ring
    _ = _ := by rw [inv_pow,Real.sq_sqrt (refreshVariance_pos hξ).le,refreshVariance,inv_div]

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
local notation "G" => stdGaussian E
local notation "Ω₀" => (E×E)×E
local notation "Ω" => Ω₀×E

/-- The pair seen before adding independent momentum-refresh noise. -/
def preMomentum (b ξ : ℝ) (z : Ω₀) : E×E :=
  (z.1.1+b • z.2,(Real.sqrt (1+ξ))⁻¹ • z.1.2)

omit [Nontrivial E] in
private theorem preMomentum_measurable (b ξ : ℝ) : Measurable (preMomentum (E:=E) b ξ) := by
  unfold preMomentum
  fun_prop

def momentumPreparation (ρ : Measure (E×E)) (b ξ : ℝ) : Measure (E×E) :=
  (ρ.prod G).map (preMomentum b ξ)

instance momentumPreparation_probability (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (b ξ : ℝ) : IsProbabilityMeasure (momentumPreparation ρ b ξ) :=
  (Measure.isProbabilityMeasure_map_iff (preMomentum_measurable (E:=E) b ξ).aemeasurable).2 inferInstance

/-- Conditional absolute momentum log-density score given the physical
heat-refreshed position. It is not a score pushed through A′ or Y. -/
def physicalAbsoluteMomentumScore (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (b ξ : ℝ) (q : E×E) : E :=
  logDensityScore ((momentumPreparation ρ b ξ).condKernel q.1) (refreshVariance ξ) q.2

private def momentumRealization (b ξ : ℝ) (z : Ω) : E×E×E :=
  ((preMomentum b ξ z.1).1,(preMomentum b ξ z.1).2,z.2)

def actualMomentumObservation (b ξ : ℝ) (z : Ω) : E×E :=
  physicalNoises b ξ (z.1.1,z.1.2,z.2)

omit [Nontrivial E] in
private theorem actualMomentumObservation_measurable (b ξ : ℝ) :
    Measurable (actualMomentumObservation (E:=E) b ξ) := by
  obtain ⟨_,hP⟩ := physicalNoises_lipschitz (E:=E) b ξ
  exact hP.continuous.measurable.comp
    (MeasurableEquiv.prodAssoc : Ω ≃ᵐ (E×E)×(E×E)).measurable

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem momentum_observation_eq (b : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    (fun z : Ω => ((momentumRealization b ξ z).1,
      heatObservation (refreshVariance ξ) (momentumRealization b ξ z).2)) =
      actualMomentumObservation b ξ := by
  funext z
  unfold momentumRealization heatObservation actualMomentumObservation physicalNoises preMomentum
  simp only [smul_add,smul_smul,sqrt_refreshVariance hξ]

/-- Exact conditional regression on the two physical Gaussian draws.
Position is retained with its actual noise; the mark is the last noise
alone, scaled by the real refresh standard deviation. -/
theorem physical_absolute_momentum_regression (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (hP : Integrable (Prod.snd : E×E → E) ρ) (b : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    let μ := (ρ.prod G).prod G
    let Y := actualMomentumObservation b ξ
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    μ[fun z : Ω => -(Real.sqrt (refreshVariance ξ))⁻¹ • z.2 |
      (inferInstance : MeasurableSpace (E×E)).comap Y] =ᵐ[μ]
      fun z => physicalAbsoluteMomentumScore ρ b ξ (Y z) := by
  dsimp only
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let μ := (ρ.prod G).prod G
  let p := momentumPreparation ρ b ξ
  have hD : p.fst ⊗ₘ p.condKernel = p := p.disintegrate p.condKernel
  have hm : Measurable (momentumRealization (E:=E) b ξ) :=
    ((measurable_fst.comp ((preMomentum_measurable b ξ).comp measurable_fst)).prodMk
      ((measurable_snd.comp ((preMomentum_measurable b ξ).comp measurable_fst)).prodMk
        measurable_snd))
  have hM : μ.map (momentumRealization b ξ) =
      p.fst ⊗ₘ (p.condKernel ×ₖ Kernel.const E G) := by
    have hh := compProd_prod_gaussian p.fst p.condKernel
    rw [hD] at hh
    refine Eq.trans ?_ hh
    change μ.map ((MeasurableEquiv.prodAssoc : (E×E)×E ≃ᵐ E×(E×E)) ∘
      Prod.map (preMomentum b ξ) id) = (p.prod G).map MeasurableEquiv.prodAssoc
    have hProd : Measurable (Prod.map (preMomentum (E:=E) b ξ) (id : E→E)) :=
      ((preMomentum_measurable b ξ).comp measurable_fst).prodMk measurable_snd
    rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable hProd,
      ← Measure.map_prod_map (ρ.prod G) G (preMomentum_measurable b ξ) measurable_id,
      Measure.map_id]
    rfl
  have hP' : Integrable (Prod.snd : E×E→E) (p.fst ⊗ₘ p.condKernel) := by
    rw [hD]
    apply (integrable_map_measure measurable_snd.stronglyMeasurable.aestronglyMeasurable
      (preMomentum_measurable b ξ).aemeasurable).2
    exact (hP.comp_fst G).smul _
  have hh := heatScore_from_realization μ p.fst p.condKernel hm hM hP'
    (refreshVariance_pos hξ)
  rw [momentum_observation_eq b hξ] at hh
  refine hh.trans (Eventually.of_forall fun z => ?_)
  have hs := congrArg Prod.snd (congrFun (momentum_observation_eq (E:=E) b hξ) z)
  change heatObservation (refreshVariance ξ) (momentumRealization b ξ z).2 =
    (actualMomentumObservation b ξ z).2 at hs
  change logDensityScore (p.condKernel (momentumRealization b ξ z).1) (refreshVariance ξ)
    (heatObservation (refreshVariance ξ) (momentumRealization b ξ z).2) =
      physicalAbsoluteMomentumScore ρ b ξ (actualMomentumObservation b ξ z)
  rw [hs]
  rfl

/-- A fourth-moment contraction on the joint actual refreshed phase law.
No conditional fourth bound in a fixed position fibre is assumed. -/
theorem physical_absolute_momentum_fourth (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (hP : Integrable (Prod.snd : E×E → E) ρ) (b : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    MemLp (physicalAbsoluteMomentumScore ρ b ξ) 4 (noisyPhase ρ b ξ) ∧
      (∫ q, ‖physicalAbsoluteMomentumScore ρ b ξ q‖^4 ∂noisyPhase ρ b ξ) ≤
        ((1+ξ)/ξ)^2*(∫ y, ‖y‖^4 ∂G) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let μ := (ρ.prod G).prod G
  let Y := actualMomentumObservation (E:=E) b ξ
  let S := physicalAbsoluteMomentumScore ρ b ξ
  let f := fun z : Ω => -(Real.sqrt (refreshVariance ξ))⁻¹ • z.2
  have hY := actualMomentumObservation_measurable (E:=E) b ξ
  let A := (MeasurableEquiv.prodAssoc : Ω ≃ᵐ (E×E)×(E×E))
  have hA : μ.map A = ρ.prod ((G).prod G) := Measure.prodAssoc_prod
  obtain ⟨_,hP₀⟩ := physicalNoises_lipschitz (E:=E) b ξ
  have hLaw : μ.map Y = noisyPhase ρ b ξ := by
    change μ.map (physicalNoises b ξ ∘ A) = _
    rw [←Measure.map_map hP₀.continuous.measurable A.measurable,hA]
    rfl
  have hS : StronglyMeasurable S :=
    measurable_conditional_logScore (momentumPreparation ρ b ξ).condKernel (refreshVariance_pos hξ)
  have hRaw : MemLp (id : E → E) 4 G := IsGaussian.memLp_id _ _ (by norm_num)
  have hF : MemLp f 4 μ := (hRaw.const_smul _).comp_snd _
  have hC : μ[f | (inferInstance : MeasurableSpace (E×E)).comap Y] =ᵐ[μ] fun z => S (Y z) :=
    physical_absolute_momentum_regression ρ hP b hξ
  have hCE : MemLp (fun z => S (Y z)) 4 μ :=
    (memLp_congr_ae hC).1 (hF.condExp (m:=(inferInstance : MeasurableSpace (E×E)).comap Y) (by norm_num))
  constructor
  · rw [←hLaw]
    exact (memLp_map_measure_iff hS.aestronglyMeasurable hY.aemeasurable).mpr hCE
  · change (∫ q, ‖S q‖^4 ∂noisyPhase ρ b ξ) ≤ _
    have hs4 : AEStronglyMeasurable (fun q => ‖S q‖^4) (μ.map Y) := (hS.norm.pow 4).aestronglyMeasurable
    rw [←hLaw,integral_map hY.aemeasurable hs4]
    have hJ : (∫ z, ‖μ[f | (inferInstance : MeasurableSpace (E×E)).comap Y] z‖^4 ∂μ) ≤ ∫ z, ‖f z‖^4 ∂μ := by
      have hI : Integrable (fun z => ‖f z‖^((4:ℕ):ℝ)) μ := by
        simpa using hF.integrable_norm_pow (p:=4) (by norm_num)
      simpa only [Real.rpow_natCast] using
        (integral_norm_condExp_rpow_le (m:=(inferInstance : MeasurableSpace (E×E)).comap Y) (p:=((4:ℕ):ℝ)) (by norm_num) hI)
    calc
      _ = ∫ z, ‖μ[f | (inferInstance : MeasurableSpace (E×E)).comap Y] z‖^4 ∂μ :=
        integral_congr_ae (hC.symm.mono (fun z hz => congrArg (fun y : E => ‖y‖^4) hz))
      _ ≤ _ := hJ
      _ = _ := by
        let f₀ := fun y : E => ‖-(Real.sqrt (refreshVariance ξ))⁻¹ • y‖^4
        change (∫ z : Ω, f₀ z.2 ∂(ρ.prod G).prod G) = _
        rw [integral_fun_snd f₀]
        simp only [probReal_univ,one_smul,f₀,norm_smul,Real.norm_eq_abs,abs_neg,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_pow,integral_const_mul,
          refresh_inv_fourth hξ]

end Hilbert

theorem next_comparison_input_absolute_momentum_fourth {p d : ℕ} {q L : ℝ}
    [Nontrivial (Space d)] (F : Frame p q L (Space d)) (n : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (hist : ℕ → ℝ×ℝ) (j : ℕ) :
    let Λ := actualShiftedPhase F n ξ hist j
    let b := length (hist j).1 (hist j).2
    let S := physicalAbsoluteMomentumScore Λ b ξ
    MemLp S 4 (phaseLaw F n ξ hist (j+1)) ∧
      (∫ z, ‖S z‖^4 ∂phaseLaw F n ξ hist (j+1)) ≤
        ((1+ξ)/ξ)^2*(d:ℝ)^2*scalarGaussianFourth := by
  dsimp only
  let Λ := actualShiftedPhase F n ξ hist j
  let b := length (hist j).1 (hist j).2
  have hM : HasMoment Λ := by
    have hh := phaseLaw_hasMoment F n ξ hist j
    let : IsProbabilityMeasure (phaseLaw F n ξ hist j) := hh.1
    obtain ⟨_,hW⟩ := frozenImpulse_lipschitz F n (hist j).1 (hist j).2
    exact beforeNoiseLaw_hasMoment hh.2 (baseLaw_exponential _ _ _) _ hW
  have hx : Integrable (Prod.snd : Space d×Space d → Space d) Λ := by
    refine integrable_of_growth hM measurable_snd.stronglyMeasurable.aestronglyMeasurable (C:=1) 1 ?_
    filter_upwards with z
    have hn := norm_snd_le z
    simp only [one_mul,pow_one]
    linarith
  have hg : (∫ y : Space d, ‖y‖^4 ∂stdGaussian (Space d)) ≤ (d:ℝ)^2*scalarGaussianFourth := by
    simpa only [Fintype.card_fin] using (stdGaussian_fourth_dim_bound (I:=Fin d))
  obtain ⟨hLp,hEstimate⟩ := physical_absolute_momentum_fourth Λ hx b hξ
  change MemLp _ 4 (noisyPhase Λ b ξ) ∧ (∫ z, ‖_‖^4 ∂noisyPhase Λ b ξ) ≤ _
  refine ⟨hLp,hEstimate.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans_eq (by ring)

end
end ColdStartV13.VisitActualSourceMomentumFourth

open ColdStartV13.VisitActualSourceMomentumFourth
#print axioms physical_absolute_momentum_regression
#print axioms physical_absolute_momentum_fourth
#print axioms next_comparison_input_absolute_momentum_fourth
