import ColdStartV13.VisitSparePhysical

/-!
# The analytical spare reveal on the actual indexed Gaussian source

We enlarge the source by exactly one independent standard Gaussian row
for analysis only; no new row is charged to the executable controller.
The first Gaussian array remains the indexed physical array used to
populate the controller cache.
-/

namespace ColdStartV13.VisitSpareSource

open VisitSparePhysical VisitSpareRead VisitSpareAttenuation VisitArrayConditioning
open VisitGaussianSupply VisitRankOneGaussian VisitController
open MeasureTheory ProbabilityTheory WithLp Real

noncomputable section

def physicalSpareReveal {d : ℕ} (p H t : ℕ) (g₁ g₂ u : ℝ) (P : Vec d)
    (z : Realization d × Space d) : ArraySpace (actualCount p H) d :=
  attenuateSample (lift (actualDirection p H g₁ g₂)) (lift (basis (spareID p H)))
    (spareGain (actualDirection p H g₁ g₂) (spareID p H) (precisionGain u))
    (√(1-(spareGain (actualDirection p H g₁ g₂) (spareID p H) (precisionGain u))^2))
    (toLp 2 P) (indexedArray p t (actualCount p H) z.1,z.2)

theorem sourceSpare_read_complement {p d : ℕ} (hp : 1 ≤ p)
    (H t : ℕ) (g₁ g₂ : ℝ) {u : ℝ} (hu : 10 ≤ u) (P : Vec d) :
    let β := precisionGain u
    let e := actualDirection p H g₁ g₂
    let j := spareID p H
    let Q := lift (observedColumn e j β)
    ((baseMeasure d).prod (stdGaussian (Space d))).map
      (readAndComplement Q ∘ physicalSpareReveal p H t g₁ g₂ u P) =
      ((stdGaussian (Space d)).map (gainRead β (√(1-β^2)) (toLp 2 P))).prod
        ((stdGaussian (ArraySpace (actualCount p H) d)).map (remainder Q)) := by
  dsimp only
  let β := precisionGain u
  let e := actualDirection p H g₁ g₂
  let j := spareID p H
  let a := spareGain e j β
  let Q := lift (d:=d) (observedColumn e j β)
  let sourceMap := Prod.map (indexedArray (d:=d) p t (actualCount p H)) (id : Space d → Space d)
  have hi : Measurable (indexedArray (d:=d) p t (actualCount p H)) := by
    unfold indexedArray source
    change Measurable (fun ω : Realization d => toLp 2 (fun ij : Fin (actualCount p H) × Fin d => ω _))
    apply Measurable.comp (by fun_prop)
    exact measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  have hs : Measurable sourceMap := hi.prodMap measurable_id
  have hg : Measurable (readAndComplement Q ∘ attenuateSample (lift e) (lift (basis j)) a (√(1-a^2)) (toLp 2 P)) := by
    unfold readAndComplement attenuateSample replaceProjection
    fun_prop
  have hm : ((baseMeasure d).prod (stdGaussian (Space d))).map sourceMap =
      (stdGaussian (ArraySpace (actualCount p H) d)).prod (stdGaussian (Space d)) := by
    rw [← Measure.map_prod_map _ _ hi measurable_id,Measure.map_id,
      (indexedArray_standard (d:=d) p t (actualCount p H)).map_eq]
  change ((baseMeasure d).prod (stdGaussian (Space d))).map
      ((readAndComplement Q ∘ attenuateSample (lift e) (lift (basis j)) a (√(1-a^2)) (toLp 2 P)) ∘ sourceMap) = _
  rw [← Measure.map_map hg hs,hm]
  exact actual_spare_attenuation hp H g₁ g₂ hu (toLp 2 P)

end
end ColdStartV13.VisitSpareSource
