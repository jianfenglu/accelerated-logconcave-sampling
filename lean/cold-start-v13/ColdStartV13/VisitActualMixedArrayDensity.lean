import ColdStartV13.VisitComplementDensity
import ColdStartV13.VisitActualPositionSourceLaw

/-! The literal mixed physical/auxiliary/spare source tape has a
nonsingular density in exact read-plus-complement coordinates after
the actual scheduled refresh. The retained position/momentum law is the
previously checked mixed source law, not a relabeled independent model. -/
namespace ColdStartV13.VisitActualMixedArrayDensity
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitObservedPhaseDensityEnvelope
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open private precisionGain_bounds column_geometry from ColdStartV13.VisitSparePhysical
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1500000

theorem actual_mixed_observed_isometry {grid d : ℕ}
    (H nw : ℕ) (hgrid : 1 ≤ grid) (g₁ g₂ : ℝ)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ)
    (hζ₀ : ∀ i, 0 ≤ ζ i) (hζ₁ : ∀ i, ζ i ≤ 1) {p : ℝ} (hp : 10 ≤ p) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let Q := lift (d:=d) (observedColumn (spareCompletion η) (Fin.last n) (precisionGain p))
    Q.adjoint.comp Q = ContinuousLinearMap.id ℝ (Space d) := by
  intro n η Q
  let e := spareCompletion η
  let j := Fin.last n
  let β := precisionGain p
  have hbase := paddedCoeff_mass grid H nw hgrid g₁ g₂
  have hη : ∑ i,(η i)^2 ≤ 1/128 := (reduced_mass _ ζ hζ₀ hζ₁).trans hbase
  have h₁ : ∑ i,(η i)^2 ≤ 1 := hη.trans (by norm_num)
  have hR0 : 0 < 1-∑ i,(η i)^2 := by linarith
  have he : e j = √(1-∑ i,(η i)^2) := by
    exact @Fin.snoc_last n (fun _ => ℝ) (√(1-∑ i,(η i)^2)) η
  have hSp : 0 < e j := he ▸ Real.sqrt_pos.2 hR0
  have hRlo : 127/128 ≤ (e j)^2 := by rw [he,Real.sq_sqrt hR0.le]; linarith
  obtain ⟨hβ,hβlo,hβhi⟩ := precisionGain_bounds hp
  have hLow : 1-(e j)^2 ≤ β^2 := by dsimp [β]; linarith
  obtain ⟨_,hCol⟩ := column_geometry e j β (spareCompletion_unit η h₁) hSp hLow hβhi hβ
  exact lift_isometry _ hCol

theorem swap_momentum_read {d : ℕ} (μ : Measure (Space d×Space d))
    [IsProbabilityMeasure μ] (β σ : ℝ) :
    (((μ.map (Prod.swap : Space d×Space d → Space d×Space d)).prod
      (stdGaussian (Space d))).map
          (fun z : (Space d×Space d)×Space d => (gainRead β σ z.1.1 z.2,z.1.2))).map
        ((WithLp.toLp 2) ∘ (Prod.swap : Space d×Space d → Space d×Space d)) =
      (momentumObservedLaw μ β σ).map (WithLp.toLp 2) := by
  let R := fun z : (Space d×Space d)×Space d => (gainRead β σ z.1.1 z.2,z.1.2)
  have hR : Measurable R := by unfold R gainRead; fun_prop
  have hm := (WithLp.measurable_toLp 2 (Space d×Space d)).comp measurable_swap
  have hT : Measurable (observeMomentum (E:=Space d) β σ) := by unfold observeMomentum; fun_prop
  have hP := Measure.map_prod_map μ (stdGaussian (Space d)) measurable_swap
    (measurable_id : Measurable (id : Space d → Space d))
  rw [Measure.map_id] at hP
  change (((μ.map Prod.swap).prod (stdGaussian (Space d))).map R).map _ = _
  rw [hP,Measure.map_map hm hR,Measure.map_map (hm.comp hR) (measurable_swap.prodMap measurable_id),
    momentumObservedLaw,Measure.map_map (WithLp.measurable_toLp _ _) hT]
  rfl

/-- Exact full mixed-array density, including complement coordinates,
at a real frozen-history comparison step (the step-index starts from a
refresh). Its polynomial gradient ratio in the split chart is linear. -/
theorem actual_mixed_array_density {grid rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (jstep : ℕ)
    (H nw time : ℕ) (hgrid : 1 ≤ grid) (g₁ g₂ : ℝ)
    (paths : Fin nw → List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ)
    (hζ₀ : ∀ i, 0 ≤ ζ i) (hζ₁ : ∀ i, ζ i ≤ 1)
    {p : ℝ} (hp : 10 ≤ p) :
    let μ := phaseLaw F depth ξ history (jstep+1)
    let ρ := μ.map (Prod.swap : Space d×Space d → Space d×Space d)
    let n := (paddedRows grid H nw g₁ g₂).length
    let tags := actualMixedTags H time g₁ g₂ paths
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let e := spareCompletion η
    let β := precisionGain p
    let j := Fin.last n
    let a := spareGain e j β
    let Q₁ := lift (d:=d) e
    let Q := lift (d:=d) (observedColumn e j β)
    let hQ := actual_mixed_observed_isometry (d:=d) H nw hgrid g₁ g₂ ζ hζ₀ hζ₁ hp
    let G := stdGaussian (Space d)
    let O := fun z : (Space d×Space d)×(Realization d×Space d) =>
      let y := attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) z.1.1
        (taggedArray tags z.2.1,z.2.2)
      (WithLp.toLp 2 (z.1.2,Q.adjoint y),remComp Q hQ y)
    let μchart := (ρ.prod ((baseMeasure d).prod G)).map O
    ∃ f : Joint (Space d) × Complement Q → ℝ,
      μchart = densityLaw ((volume : Measure (Joint (Space d))).prod
        (volume : Measure (Complement Q))) f ∧
      ContDiff ℝ 2 f ∧ (∀ y,0 < f y) ∧
      ∃ C > (0:ℝ), ∀ y, ‖fderiv ℝ f y‖ ≤ C*(1+‖y‖)*f y := by
  intro μ ρ n tags η e β j a Q₁ Q hQ G O μchart
  have hμP : IsProbabilityMeasure μ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let : IsProbabilityMeasure μ := hμP
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 hμP
  let A := fun z : (Space d×Space d)×(Realization d×Space d) =>
    let y := attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) z.1.1
      (taggedArray tags z.2.1,z.2.2)
    ((Q.adjoint y,z.1.2),remainder Q y)
  let A' := fun z : (Space d×Space d)×ArraySpace (n+1) d => (WithLp.toLp 2 (Prod.swap z.1),z.2)
  let B := fun z : (Space d×Space d)×Space d => (gainRead β (√(1-β^2)) z.1.1 z.2,z.1.2)
  have hA : Measurable A := by
    let L := fun x : (Space d×Space d)×(ArraySpace (n+1) d×Space d) =>
      let y := attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) x.1.1 x.2
      ((Q.adjoint y,x.1.2),remainder Q y)
    have hL : Continuous L := by unfold L attenuateSample replaceProjection; fun_prop
    let K : (Space d×Space d)×(Realization d×Space d) → (Space d×Space d)×(ArraySpace (n+1) d×Space d) := fun z =>
      (z.1, taggedArray (d:=d) tags z.2.1,z.2.2)
    have hK : Measurable K := measurable_fst.prodMk
      (((taggedArray_measurable (d:=d) tags).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
    change Measurable (L ∘ K)
    exact hL.measurable.comp hK
  have hA' : Measurable (A' : (Space d×Space d)×ArraySpace (n+1) d →
      Joint (Space d)×ArraySpace (n+1) d) :=
    ((WithLp.measurable_toLp _ _).comp measurable_swap).prodMap measurable_id
  have hExact := actual_mixed_position_chart_law ρ H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  change (ρ.prod ((baseMeasure d).prod G)).map A =
    ((ρ.prod G).map B).prod ((stdGaussian (ArraySpace (n+1) d)).map (remainder Q)) at hExact
  let m := (ρ.prod ((baseMeasure d).prod G)).map (A' ∘ A)
  have hM : m = ((momentumObservedLaw μ β (√(1-β^2))).map (WithLp.toLp 2)).prod
      ((stdGaussian (ArraySpace (n+1) d)).map (remainder Q)) := by
    unfold m
    rw [← Measure.map_map hA' hA,hExact]
    change (((ρ.prod G).map B).prod
      ((stdGaussian (ArraySpace (n+1) d)).map (remainder Q))).map
        (Prod.map ((WithLp.toLp 2) ∘ Prod.swap) id) = _
    rw [← Measure.map_prod_map _ _ ((WithLp.measurable_toLp _ _).comp measurable_swap) measurable_id,
      Measure.map_id, swap_momentum_read μ β (√(1-β^2))]
  obtain ⟨hb,hβ₀,hβ₁⟩ := precisionGain_bounds hp
  have hβL : 0 ≤ β := hb.le
  have hβU : β ≤ 1 := (sq_le_sq₀ hb.le (by norm_num : 0 ≤ (1:ℝ))).1 (by simpa using hβ₁)
  have Fden := actual_observed_phase_density_envelope F depth hξ history jstep hβL hβU
  obtain ⟨hLaw,hDiff,hPos,C,hC,hGrowth⟩ := Fden
  dsimp only at hLaw hDiff hPos hGrowth
  rw [hLaw] at hM
  have ht := densityLaw_of_ambient_residual_product Q hQ m _ hM hDiff hPos hC.le hGrowth
  dsimp only at ht
  have hm : μchart = m.map (Prod.map id (remComp Q hQ)) := by
    unfold μchart m
    rw [Measure.map_map (measurable_id.prodMap (remComp Q hQ).continuous.measurable)
      (hA'.comp hA)]
    congr 1
    funext z
    simp [O,A,A',Function.comp_def,remComp_remainder]
  rw [hm]
  exact ⟨_,ht.1,ht.2.1,ht.2.2.1,C+1,by positivity,ht.2.2.2⟩

end
end ColdStartV13.VisitActualMixedArrayDensity
#print axioms ColdStartV13.VisitActualMixedArrayDensity.actual_mixed_array_density
