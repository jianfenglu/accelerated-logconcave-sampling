import ColdStartV13.VisitSubtreeTape

/-! The exact scalar tape partition in the Gaussian executor also has
the source's independent *standard vector* block law, without ordering
or covariance assumptions on transformed outputs. -/
namespace ColdStartV13.VisitVectorSubtreeTape

open ColdStartV13.VisitSubtreeTape ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitController ColdStartV13.VisitDistinctReferences ColdStartV13.VisitGaussianSupply
open MeasureTheory ProbabilityTheory WithLp

noncomputable section

theorem scalar_block_to_vectors {I : Type*} [Fintype I] (d : ℕ) :
    MeasurePreserving (fun (u : I×Fin d→ℝ) i => toLp 2 (fun j => u (i,j)) : (I×Fin d→ℝ) → I→Space d)
      (Measure.pi (fun _ : I×Fin d => gaussianReal 0 1))
      (Measure.pi (fun _ : I => stdGaussian (Space d))) := by
  let g := gaussianReal 0 1
  let e := MeasurableEquiv.curry I (Fin d) ℝ
  have hc : MeasurePreserving e
      (Measure.pi (fun _ : I×Fin d => g)) (Measure.pi (fun _ : I => Measure.pi fun _ : Fin d => g)) :=
    ⟨e.measurable,by simpa only [Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_curry (ι:=I) (κ:=Fin d) (fun _ _ => g))⟩
  have hw : MeasurePreserving (fun (a : I→Fin d→ℝ) i => toLp 2 (a i) : (I→Fin d→ℝ) → I→Space d)
      (Measure.pi (fun _ : I => Measure.pi fun _ : Fin d => g))
      (Measure.pi fun _ : I => stdGaussian (Space d)) :=
    measurePreserving_pi _ _ (f:=fun _ => toLp 2) (fun _ => ⟨by fun_prop,map_pi_eq_stdGaussian⟩)
  exact hw.comp hc

theorem vector_block_partition {p d : ℕ} (address : Request p×Fin d→Address d)
    (hAddress : Function.Injective address) (q L : ℝ) (k : ℕ) (cfg : Config p d)
    (hG : Good cfg) (hD : DistinctConfig cfg) :
    let blocks := partition q L k cfg
    HasLaw (fun (ω : Realization d) (b : Block blocks) (j : BlockSlot blocks b) =>
      (toLp 2 (fun l => ω (address (blockLabel blocks b j,l))) : Space d))
      (Measure.pi (fun b : Block blocks =>
        Measure.pi (fun _ : BlockSlot blocks b => stdGaussian (Space d)))) (baseMeasure d) := by
  intro blocks
  have h := partition_gaussian address hAddress q L k cfg hG hD
  let read := fun (ω : Realization d) (b : Block blocks) (j : BlockSlot blocks b × Fin d) =>
    ω (address (blockLabel blocks b j.1,j.2))
  have hR : AEMeasurable read (baseMeasure d) := h.aemeasurable
  let f := fun (b : Block blocks) (x : BlockSlot blocks b × Fin d→ℝ) (i : BlockSlot blocks b) =>
    (toLp 2 (fun j => x (i,j)) : Space d)
  have hm := measurePreserving_pi _ _ (f:=f)
    (fun _ => scalar_block_to_vectors d)
  refine ⟨hm.measurable.comp_aemeasurable hR,?_⟩
  change (baseMeasure d).map ((fun a b=> f b (a b)) ∘ read) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hm.measurable.aemeasurable hR,h.map_eq]
  exact hm.map_eq

end
end ColdStartV13.VisitVectorSubtreeTape
