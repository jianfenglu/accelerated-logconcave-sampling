import ColdStartV13.SourceMomentumDensity
import ColdStartV13.SourceGibbsInvariant
import ColdStartV13.ScheduledComparisonLaw

/-! Exact source position likelihood representative and marginal
Fisher comparison on the scheduled Gaussian comparison phase. -/
namespace ColdStartV13.SourceScheduledFisher
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.HeatConditionalDissipation ColdStartV13.GibbsCurvature
open ColdStartV13.HeatPosteriorUpper ColdStartV13.EntropyJacobian
open ColdStartV13.SourcePhaseFisher ColdStartV13.SourcePhaseRetained
open ColdStartV13.SourcePhaseScoreDensity ColdStartV13.SourceMomentumDensity
open ColdStartV13.SourceGibbsInvariant ColdStartV13.ComparisonMomentStep
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonTableTree ColdStartV13.ExponentialSquareMoment ColdStartV13.ComparisonPhysicalDraws
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem noisyPhase_position_logRatio (p : Measure (E×E)) [IsProbabilityMeasure p]
    {b ξ : ℝ} (hb : 0 < b) (hξ : 0 < ξ) {V : E→ℝ} (hV : ContDiff ℝ 1 V)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume) :
    let Λ := noisyPhase p b ξ
    ∃ R : E×E→ℝ, llr Λ ((gibbs V).prod (stdGaussian E)) =ᵐ[Λ] R ∧
      ∀ᵐ z ∂Λ, ∀ x, gradient (fun y => R (y,z.2)) x =
        retainedPositionScore p b ξ V (x,z.2) := by
  intro Λ
  let ρ := retainedPrior p ξ
  let Q := (gibbs V).prod (stdGaussian E)
  let J := heatJoint ρ.fst ρ.condKernel (b^2)
  let T : E×E≃ᵐ E×E := MeasurableEquiv.prodComm
  let : IsProbabilityMeasure Λ := noisyPhase_probability p b ξ
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  have hΛ : Λ.map T = J := noisyPhase_eq_heatJoint_retained p hb.le ξ
  have hQ : Q.map T = (stdGaussian E).prod (gibbs V) := Measure.prod_swap (μ:=gibbs V) (ν:=stdGaussian E)
  have hd := retained_phase_log_representative ρ.fst (stdGaussian E) ρ.condKernel
    (retained_momentum_ac_stdGaussian p hξ) (sq_pos_of_pos hb) hV hIV
  dsimp only at hd
  let S := fun z : E×E => Real.log ((ρ.fst.rnDeriv (stdGaussian E) z.1).toReal *
    density (ρ.condKernel z.1) (b^2) z.2 / normalizedDensity V z.2)
  have hAC : Λ ≪ Q := by
    have ht : (Λ.map T).map T = Λ := by rw [Measure.map_map T.measurable T.measurable]; exact Measure.map_id
    have hq : (Q.map T).map T = Q := by rw [Measure.map_map T.measurable T.measurable]; exact Measure.map_id
    rw [← ht,← hq]
    exact T.measurableEmbedding.absolutelyContinuous_map (hΛ.symm ▸ hQ.symm ▸ hd.1)
  have hc := hAC.ae_eq (T.measurableEmbedding.rnDeriv_map Λ Q)
  have hS : llr J (Q.map T) =ᵐ[J] S := by rw [hQ]; exact hd.2.1
  have hS' : (fun z => llr J (Q.map T) (T z)) =ᵐ[Λ] S ∘ T := by
    change ∀ᵐ z ∂Λ, llr J (Q.map T) (T z) = S (T z)
    have hPull : ∀ᵐ z ∂Λ.map T, llr J (Q.map T) z = S z := by rw [hΛ]; exact hS
    exact ae_of_ae_map T.measurable.aemeasurable hPull
  have hD : llr Λ Q =ᵐ[Λ] (fun z => llr J (Q.map T) (T z)) := by
    filter_upwards [hc] with z hz
    unfold llr
    rw [← hΛ,hz]
  refine ⟨S ∘ T,hD.trans hS',?_⟩
  have hν : Λ.map Prod.snd = ρ.fst := by
    have h := congrArg Measure.fst hΛ
    have hJF : J.fst = ρ.fst := by
      change (heatJoint ρ.fst ρ.condKernel (b^2)).fst = _
      rw [heatJoint_eq_compProd,Measure.fst_compProd]
    rw [hJF] at h
    unfold Measure.fst at h
    rw [Measure.map_map measurable_fst T.measurable] at h
    exact h
  have hPull : ∀ᵐ a ∂Λ.map Prod.snd, ∀ x,
      gradient (fun y => S (a,y)) x = retainedPositionScore p b ξ V (x,a) := by
    rw [hν]
    exact hd.2.2
  exact ae_of_ae_map measurable_snd.aemeasurable hPull

variable {p d : ℕ} {q L : ℝ}

def scheduledPreNoise (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (j : ℕ) : Measure (Space d×Space d) :=
  beforeNoiseLaw (phaseLaw F depth ξ history j) (baseLaw p (depth+1) d)
    (length (history j).1 (history j).2) (frozenImpulse F depth (history j).1 (history j).2)

instance scheduledPreNoise_probability (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (j : ℕ) : IsProbabilityMeasure (scheduledPreNoise F depth ξ history j) := by
  obtain ⟨hP,_⟩ := phaseLaw_hasMoment F depth ξ history j
  let : IsProbabilityMeasure (phaseLaw F depth ξ history j) := hP
  obtain ⟨_,hW⟩ := frozenImpulse_lipschitz F depth (history j).1 (history j).2
  exact beforeNoiseLaw_probability _ _ _ hW

theorem scheduledPreNoise_hasMoment (F : Frame p q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (j : ℕ) : HasMoment (scheduledPreNoise F depth ξ history j) := by
  obtain ⟨hP,hM⟩ := phaseLaw_hasMoment F depth ξ history j
  let : IsProbabilityMeasure (phaseLaw F depth ξ history j) := hP
  obtain ⟨_,hW⟩ := frozenImpulse_lipschitz F depth (history j).1 (history j).2
  exact beforeNoiseLaw_hasMoment hM (baseLaw_exponential p (depth+1) d) _ hW

/-- The positional Fisher used by the manuscript at a positive
history step dominates the marginal Gibbs Fisher independent of
which faithful Gibbs potential represents the position restriction. -/
theorem scheduled_source_positionFisher (F : Frame p q L (Space d)) (depth : ℕ)
    {ξ : ℝ} (hξ : 0 < ξ) (history : ℕ→ℝ×ℝ) (j : ℕ)
    {U V : Space d→ℝ} (hU : Continuous U) (hV : ContDiff ℝ 1 V)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (hUeq : gibbs U = (phaseLaw F depth ξ history (j+1)).fst)
    {C : NNReal} (hLip : LipschitzWith C (fderiv ℝ V)) :
    let Λ := phaseLaw F depth ξ history (j+1)
    let β := scheduledPreNoise F depth ξ history j
    let b := length (history j).1 (history j).2
    let S := retainedPositionScore β b ξ V
    Integrable (fun z => ‖S z‖^2) Λ ∧
    (gibbsFisher U V Λ.fst).toReal ≤ ∫ z, ‖S z‖^2 ∂Λ ∧
    ∃ R : Space d×Space d→ℝ, llr Λ ((gibbs V).prod (stdGaussian (Space d))) =ᵐ[Λ] R ∧
      ∀ᵐ z ∂Λ, ∀ x, gradient (fun y => R (y,z.2)) x = S (x,z.2) := by
  intro Λ β b S
  have hb : 0 < b := length_pos _ _
  obtain ⟨hA,hIA,hPos,hSI,hF⟩ :=
    noisyPhase_positionFisher_le β (scheduledPreNoise_hasMoment F depth ξ history j) hb ξ hV hLip
  have hInv := source_gibbsFisher_invariant hU hA.continuous hIU hIA (hUeq.trans hPos.symm) V Λ.fst
  rw [hInv]
  exact ⟨hSI,hF,noisyPhase_position_logRatio β hb hξ hV hIV⟩

end
end ColdStartV13.SourceScheduledFisher
