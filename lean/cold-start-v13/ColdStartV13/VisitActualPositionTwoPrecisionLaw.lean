import ColdStartV13.VisitActualMixedGainTape
import ColdStartV13.VisitSpareChronologicalLaw
import ColdStartV13.HeatNoiseScore

namespace ColdStartV13.VisitActualPositionTwoPrecisionLaw
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitSpareChronologicalLaw ColdStartV13.HeatNoiseScore ColdStartV13.VisitRankOneGaussian
open scoped ProbabilityTheory MeasureTheory
noncomputable section
variable {d : ℕ}
local notation "D" => Space d
local notation "G" => stdGaussian D
local notation "L" => (D×D)×Realization d
local notation "U" => ((D×D)×(Realization d×D))×D
local notation "T" => L×D

/-- Rebracket one direct precision tape so the latent tape contains
the unchanged position Gaussian, independently of its spare innovation. -/
def reorderPos (z : U) : T×D := (((z.1.1,z.1.2.1),z.2),z.1.2.2)

theorem reorderPos_measurable : Measurable (reorderPos (d:=d)) := by
  unfold reorderPos
  fun_prop

theorem reorderPos_law (ρ : Measure (D×D)) [IsProbabilityMeasure ρ] :
    ((ρ.prod ((baseMeasure d).prod G)).prod G).map reorderPos =
      ((ρ.prod (baseMeasure d)).prod G).prod G := by
  let A : U → (L×D)×D :=
    Prod.map (MeasurableEquiv.prodAssoc (α:=D×D) (β:=Realization d) (γ:=D)).symm id
  let S : (L×D)×D → (L×D)×D :=
    MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc
  have hA : Measurable A := MeasurableEquiv.prodAssoc.symm.measurable.prodMap measurable_id
  have hM : Measurable (Prod.map (id : L→L) (Prod.swap : D×D → D×D)) :=
    measurable_fst.prodMk (measurable_swap.comp measurable_snd)
  have hS : Measurable S :=
    MeasurableEquiv.prodAssoc.symm.measurable.comp (hM.comp MeasurableEquiv.prodAssoc.measurable)
  change ((ρ.prod ((baseMeasure d).prod G)).prod G).map (S ∘ A) = _
  rw [← Measure.map_map hS hA]
  change (((ρ.prod ((baseMeasure d).prod G)).prod G).map
    (Prod.map MeasurableEquiv.prodAssoc.symm id)).map S = _
  rw [← Measure.map_prod_map _ _ MeasurableEquiv.prodAssoc.symm.measurable measurable_id,
    (measurePreserving_prodAssoc ρ (baseMeasure d) G).symm.map_eq,Measure.map_id]
  change Measure.map (((MeasurableEquiv.prodAssoc (α:=L) (β:=D) (γ:=D)).symm ∘
    Prod.map id Prod.swap) ∘ MeasurableEquiv.prodAssoc) _ = _
  rw [← Measure.map_map (MeasurableEquiv.prodAssoc.symm.measurable.comp hM)
    MeasurableEquiv.prodAssoc.measurable,(measurePreserving_prodAssoc (ρ.prod (baseMeasure d)) G G).map_eq,
    ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable hM,
    ← Measure.map_prod_map (ρ.prod (baseMeasure d)) ((G).prod G) measurable_id measurable_swap,
    Measure.map_id,Measure.prod_swap,(measurePreserving_prodAssoc (ρ.prod (baseMeasure d)) G G).symm.map_eq]

set_option maxHeartbeats 1400000 in
/-- The exact executable chronological high→low raw observed array law
jointly with the position and with the same position Gaussian, not only
a marginal equality in array coordinates. -/
theorem actual_mixed_two_precision_position_law {grid : ℕ}
    (ρ : Measure (D×D)) [IsProbabilityMeasure ρ]
    (H nw time : ℕ) (hgrid : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw → List (Edge grid))
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ)
    (hζ₀ : ∀ i, 0≤ζ i) (hζ₁ : ∀ i, ζ i≤1)
    {p u v : ℝ} (hp : 10≤p) (hpu : p<u) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let tags := actualMixedTags H time g₁ g₂ paths
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let e := spareCompletion η
    let j := Fin.last n
    let Q := lift (d:=d) e
    let a := spareGain e j (precisionGain u)
    let b := spareGain e j (precisionGain p)
    let θ := chronologicalGain (∑ i, (η i)^2) u p
    let μ := (ρ.prod ((baseMeasure d).prod G)).prod G
    let Y := fun z : U => attenuateSample Q (lift (basis j)) a (√(1-a^2))
      z.1.1.1 (taggedArray tags z.1.2.1,z.1.2.2)
    let Yₚ := fun z : U => attenuateSample Q (lift (basis j)) b (√(1-b^2))
      z.1.1.1 (taggedArray tags z.1.2.1,z.1.2.2)
    let X := fun z : U => heatObservation v (z.1.1.2,z.2)
    (μ.prod G).map (fun z => ((spareTransition j θ (Y z.1) z.2,X z.1),z.1.2)) =
      μ.map (fun z => ((Yₚ z,X z),z.2)) := by
  intro n tags η e j Q a b θ μ Y Yₚ X
  let E := ArraySpace (n+1) d
  let B := ((ρ.prod (baseMeasure d)).prod G)
  let P : T → D := fun ω => ω.1.1.1
  let Z : T → E := fun ω => taggedArray tags ω.1.2
  have hP : Measurable P := measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hZ : Measurable Z := (taggedArray_measurable (d:=d) tags).comp
    (measurable_snd.comp measurable_fst)
  have hη : ∑ i, (η i)^2 ≤ 1/128 :=
    (reduced_mass _ ζ hζ₀ hζ₁).trans (paddedCoeff_mass grid H nw hgrid g₁ g₂)
  let high : T×(D×D) → T×E := fun w =>
    (w.1,spareTransition j θ (attenuateSample Q (lift (basis j)) a (√(1-a^2)) (P w.1)
      (Z w.1,w.2.1)) w.2.2)
  let low : T×D → T×E := fun w =>
    (w.1,attenuateSample Q (lift (basis j)) b (√(1-b^2)) (P w.1) (Z w.1,w.2))
  have hJoint : (B.prod ((G).prod G)).map high = (B.prod G).map low :=
    reduced_chronological_spare_joint_law B η hη hp hpu hP hZ
  let out : T×E → (E×D)×D := fun w => ((w.2,heatObservation v (w.1.1.1.2,w.1.2)),w.1.2)
  have ho : Measurable out := by
    have h : Continuous (heatObservation (E:=D) v) := by unfold heatObservation; fun_prop
    exact (measurable_snd.prodMk (h.measurable.comp
      ((measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_fst)))).prodMk (measurable_snd.comp measurable_fst)
  let C : U×D → T×(D×D) :=
    MeasurableEquiv.prodAssoc ∘ Prod.map (reorderPos (d:=d)) id
  have hC : Measurable C := MeasurableEquiv.prodAssoc.measurable.comp
    (reorderPos_measurable.prodMap measurable_id)
  have hC' : (μ.prod G).map C = B.prod ((G).prod G) := by
    unfold C
    rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable (reorderPos_measurable.prodMap measurable_id),
      ← Measure.map_prod_map μ G reorderPos_measurable measurable_id,Measure.map_id,reorderPos_law,
      (measurePreserving_prodAssoc B G G).map_eq]
  have hh : Measurable high := by
    refine measurable_fst.prodMk ?_
    let F : D×(E×(D×D))→E := fun z => spareTransition j θ
      (attenuateSample Q (lift (basis j)) a (√(1-a^2)) z.1 (z.2.1,z.2.2.1)) z.2.2.2
    have hF : Continuous F := by unfold F spareTransition attenuateSample replaceProjection; fun_prop
    let k : T×(D×D)→D×(E×(D×D)) := fun z => (P z.1,Z z.1,z.2)
    have hk : Measurable k :=
      (hP.comp measurable_fst).prodMk ((hZ.comp measurable_fst).prodMk measurable_snd)
    change Measurable (F ∘ k)
    exact hF.measurable.comp hk
  have hl : Measurable low := by
    refine measurable_fst.prodMk ?_
    let F : D×(E×D)→E := fun z => attenuateSample Q (lift (basis j)) b (√(1-b^2)) z.1 z.2
    have hF : Continuous F := by unfold F attenuateSample replaceProjection; fun_prop
    let k : T×D→D×(E×D) := fun z => (P z.1,Z z.1,z.2)
    have hk : Measurable k :=
      (hP.comp measurable_fst).prodMk ((hZ.comp measurable_fst).prodMk measurable_snd)
    change Measurable (F ∘ k)
    exact hF.measurable.comp hk
  change (μ.prod G).map (out ∘ high ∘ C) = μ.map (out ∘ low ∘ reorderPos)
  rw [← Measure.map_map ho (hh.comp hC),← Measure.map_map hh hC,hC',hJoint,
    ← Measure.map_map ho (hl.comp reorderPos_measurable),
    ← Measure.map_map hl reorderPos_measurable,reorderPos_law]

end
end ColdStartV13.VisitActualPositionTwoPrecisionLaw
