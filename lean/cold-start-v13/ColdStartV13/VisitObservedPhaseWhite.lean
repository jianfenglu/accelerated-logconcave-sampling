import ColdStartV13.VisitJointPhaseWhite
import ColdStartV13.GaussianObservationTwo

/-! Exact source law when momentum is Gaussian-observed after the two
physical refresh noises. Observe (V=eta P+sigma G). Whiten the
position by its actual step length and the observed momentum by the
actual *combined* refresh/observation deviation. -/
namespace ColdStartV13.VisitObservedPhaseWhite
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.ComparisonMomentStep
open ColdStartV13.GaussianObservationTwo ColdStartV13.HeatTail
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1500000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def observeMomentum (β σ : ℝ) (z : (E×E)×E) : E×E :=
  (z.1.1, β • z.1.2 + σ • z.2)

def momentumObservedLaw (μ : Measure (E×E)) (β σ : ℝ) : Measure (E×E) :=
  (μ.prod (stdGaussian E)).map (observeMomentum β σ)

def observedWhite (b η : ℝ) (z : E×E) : Joint E :=
  WithLp.toLp 2 (b⁻¹ • z.1, η⁻¹ • z.2)

def latentWhite (b ξ β η : ℝ) (z : E×E) : Joint E :=
  WithLp.toLp 2 (b⁻¹ • z.1, (η⁻¹*β*(Real.sqrt (1+ξ))⁻¹) • z.2)

def scaledMerge (c σ η : ℝ) (z : E × (E×E)) : E×E :=
  (z.1, (η⁻¹*c) • z.2.1 + (η⁻¹*σ) • z.2.2)

theorem normalized_gaussian_sum_law {c σ η : ℝ}
    (hη : η ≠ 0) (hn : c^2+σ^2=η^2) :
    ((stdGaussian E).prod (stdGaussian E)).map
      (fun z : E×E => (η⁻¹*c) • z.1 + (η⁻¹*σ) • z.2) = stdGaussian E := by
  let γ := stdGaussian E
  let C := η⁻¹*c
  let D := η⁻¹*σ
  have hCD : C^2+(-D)^2 = 1 := by
    dsimp [C,D]
    rw [neg_sq,mul_pow,mul_pow,← mul_add,hn,← mul_pow,inv_mul_cancel₀ hη,one_pow]
  have hLaw := stdGaussian_prod_rotate (E:=E) C (-D) hCD
  have he : Prod.fst ∘ rotate (E:=E) C (-D) = fun z : E×E => C • z.1 + D • z.2 := by
    funext z
    change C • z.1 - (-D) • z.2 = C • z.1 + D • z.2
    simp
  rw [← he, ← Measure.map_map measurable_fst (rotate C (-D)).continuous.measurable, hLaw]
  rw [Measure.map_fst_prod,measure_univ,one_smul]

theorem scaledMerge_law {c σ η : ℝ} (hη : η ≠ 0) (hn : c^2+σ^2=η^2) :
    ((stdGaussian E).prod ((stdGaussian E).prod (stdGaussian E))).map
      (scaledMerge c σ η) = (stdGaussian E).prod (stdGaussian E) := by
  let γ := stdGaussian E
  let f : E×E → E := fun z => (η⁻¹*c) • z.1 + (η⁻¹*σ) • z.2
  have h := Measure.map_prod_map γ (γ.prod γ) measurable_id (g:=f) (by fun_prop)
  rw [Measure.map_id, show (γ.prod γ).map f = γ from normalized_gaussian_sum_law hη hn] at h
  exact h.symm

/-- No approximation of the actual combined fresh noise is used. -/
theorem observedWhite_noisyPhase_eq_heat (π : Measure (E×E)) [IsProbabilityMeasure π]
    {b ξ β σ η : ℝ} (hb : 0 < b) (hη : 0 < η)
    (hNoise : (β*(Real.sqrt (1+ξ))⁻¹*Real.sqrt ξ)^2 + σ^2 = η^2) :
    (momentumObservedLaw (noisyPhase π b ξ) β σ).map (observedWhite b η) =
      heatLaw (π.map (latentWhite b ξ β η)) 1 := by
  let γ := stdGaussian E
  let c := β*(Real.sqrt (1+ξ))⁻¹*Real.sqrt ξ
  have h₀ : Measurable (physicalNoises (E:=E) b ξ) := by
    unfold physicalNoises
    fun_prop
  have h₁ : Measurable (observeMomentum (E:=E) β σ) := by
    unfold observeMomentum
    fun_prop
  have h₂ : Measurable (observedWhite (E:=E) b η) :=
    (WithLp.measurable_toLp _ _).comp (by fun_prop)
  have h₃ : Measurable (latentWhite (E:=E) b ξ β η) :=
    (WithLp.measurable_toLp _ _).comp (by fun_prop)
  have hM : Measurable (scaledMerge (E:=E) c σ η) := by unfold scaledMerge; fun_prop
  let A : ((E×E)×(E×E))×E ≃ᵐ (E×E)×((E×E)×E) := MeasurableEquiv.prodAssoc
  let B : (E×E)×E ≃ᵐ E×(E×E) := MeasurableEquiv.prodAssoc
  let swap : ((E×E)×(E×E))×E ≃ᵐ (E×E)×(E×(E×E)) :=
    A.trans ((MeasurableEquiv.refl (E×E)).prodCongr B)
  have hRaw : (((π.prod (γ.prod γ)).prod γ).map swap) = π.prod (γ.prod (γ.prod γ)) := by
    have hA := (measurePreserving_prodAssoc π (γ.prod γ) γ).map_eq
    have hB := (measurePreserving_prodAssoc γ γ γ).map_eq
    change (((π.prod (γ.prod γ)).prod γ).map A) = π.prod ((γ.prod γ).prod γ) at hA
    change (((γ.prod γ).prod γ).map B) = γ.prod (γ.prod γ) at hB
    change (((π.prod (γ.prod γ)).prod γ).map ((Prod.map id B) ∘ A)) = _
    rw [← Measure.map_map (measurable_id.prodMap B.measurable) A.measurable, hA,
      ← Measure.map_prod_map _ _ measurable_id B.measurable, Measure.map_id, hB]
  have hPoint (z : ((E×E)×(E×E))×E) :
      observedWhite b η (observeMomentum β σ (physicalNoises b ξ z.1,z.2)) =
        latentWhite b ξ β η (swap z).1 + WithLp.toLp 2 (scaledMerge c σ η (swap z).2) := by
    rw [← WithLp.toLp_add]
    unfold observedWhite
    apply congrArg (WithLp.toLp 2)
    apply Prod.ext
    · change b⁻¹ • (z.1.1.1+b • z.1.2.1) = b⁻¹ • z.1.1.1 + z.1.2.1
      simp [smul_add, smul_smul, hb.ne']
    · change η⁻¹ • (β • ((Real.sqrt (1+ξ))⁻¹ • (z.1.1.2 + Real.sqrt ξ • z.1.2.2)) +
        σ • z.2) = (η⁻¹*β*(Real.sqrt (1+ξ))⁻¹) • z.1.1.2 +
          ((η⁻¹*c) • z.1.2.2 + (η⁻¹*σ) • z.2)
      simp only [smul_add, smul_smul]
      rw [show η⁻¹ * c = (η⁻¹*β*(Real.sqrt (1+ξ))⁻¹)*Real.sqrt ξ by dsimp [c]; ring]
      simp only [← mul_assoc]
      abel
  have hPMap := Measure.map_prod_map (π.prod (γ.prod γ)) γ h₀
    (measurable_id : Measurable (id : E → E))
  rw [Measure.map_id] at hPMap
  unfold momentumObservedLaw noisyPhase
  rw [hPMap, Measure.map_map h₂ h₁, Measure.map_map (h₂.comp h₁) (h₀.prodMap measurable_id)]
  let Φ := fun z : (E×E)×(E×(E×E)) =>
    latentWhite b ξ β η z.1 + WithLp.toLp 2 (scaledMerge c σ η z.2)
  have hΦ : Measurable Φ := h₃.comp measurable_fst |>.add
    ((WithLp.measurable_toLp _ _).comp (hM.comp measurable_snd))
  have he : observedWhite b η ∘ (observeMomentum β σ) ∘ (Prod.map (physicalNoises b ξ) id) =
      Φ ∘ swap := funext hPoint
  rw [Function.comp_assoc, he, ← Measure.map_map hΦ swap.measurable, hRaw]
  let N : E × (E×E) → Joint E := WithLp.toLp 2 ∘ scaledMerge c σ η
  have hNm : Measurable N := (WithLp.measurable_toLp _ _).comp hM
  have hNL : (γ.prod (γ.prod γ)).map N = stdGaussian (Joint E) := by
    rw [← Measure.map_map (WithLp.measurable_toLp _ _) hM,
      scaledMerge_law (E:=E) hη.ne' hNoise, stdGaussian_product_toL2]
  have hJoint := Measure.map_prod_map π (γ.prod (γ.prod γ)) h₃ hNm
  rw [hNL] at hJoint
  unfold heatLaw
  rw [hJoint, Measure.map_map (by fun_prop) (h₃.prodMap hNm)]
  congr 1
  funext z
  simp [Φ,N, Function.comp_def]

theorem physical_observation_variance {ξ β : ℝ} (hξ : 0 < ξ)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    let σ := Real.sqrt (1-β^2)
    let η := Real.sqrt (1-β^2/(1+ξ))
    0 < η ∧ (β*(Real.sqrt (1+ξ))⁻¹*Real.sqrt ξ)^2+σ^2 = η^2 := by
  intro σ η
  have hn : 0 < 1+ξ := by positivity
  have hs : 0 ≤ 1-β^2 := by nlinarith [pow_le_pow_left₀ hβ hβ1 2]
  have he : 0 < 1-β^2/(1+ξ) := by
    have hh : β^2/(1+ξ) < 1 := (div_lt_one hn).2 (by linarith)
    exact sub_pos.mpr hh
  constructor
  · exact Real.sqrt_pos.mpr he
  · dsimp [σ,η]
    rw [Real.sq_sqrt hs, Real.sq_sqrt he.le, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hn.le,
      Real.sq_sqrt hξ.le]
    field_simp [hn.ne']
    ring

open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
theorem actual_observed_phase_white_eq_heat {rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (j : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    let b := length (history j).1 (history j).2
    let σ := Real.sqrt (1-β^2)
    let η := Real.sqrt (1-β^2/(1+ξ))
    let prior := beforeNoiseLaw (phaseLaw F depth ξ history j) (baseLaw rows (depth+1) d) b
      (frozenImpulse F depth (history j).1 (history j).2)
    (momentumObservedLaw (phaseLaw F depth ξ history (j+1)) β σ).map (observedWhite b η) =
      heatLaw (prior.map (latentWhite b ξ β η)) 1 := by
  intro b σ η prior
  let : IsProbabilityMeasure (phaseLaw F depth ξ history j) :=
    (phaseLaw_hasMoment F depth ξ history j).1
  obtain ⟨_,hF⟩ := frozenImpulse_lipschitz F depth (history j).1 (history j).2
  let : IsProbabilityMeasure prior := beforeNoiseLaw_probability _ _ b hF
  obtain ⟨hη,hN⟩ := physical_observation_variance hξ hβ hβ1
  change (momentumObservedLaw (noisyPhase prior b ξ) β σ).map (observedWhite b η) = _
  exact observedWhite_noisyPhase_eq_heat prior (length_pos _ _) hη hN

end
end ColdStartV13.VisitObservedPhaseWhite
#print axioms ColdStartV13.VisitObservedPhaseWhite.normalized_gaussian_sum_law
#print axioms ColdStartV13.VisitObservedPhaseWhite.observedWhite_noisyPhase_eq_heat

#print axioms ColdStartV13.VisitObservedPhaseWhite.physical_observation_variance
#print axioms ColdStartV13.VisitObservedPhaseWhite.actual_observed_phase_white_eq_heat
