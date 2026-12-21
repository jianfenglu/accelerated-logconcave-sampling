import ColdStartV13.VisitSubarrayCoordinates
import ColdStartV13.VisitReducedPaddedRows
import ColdStartV13.VisitReducedSpareLaw

namespace ColdStartV13.VisitReducedArrayGainGeometry

open MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open VisitArrayConditioning VisitGaussianSupply VisitController
open VisitRankOneGaussian VisitSpareAttenuation
open VisitReducedInitialRow VisitReducedSpareLaw VisitSparePhysical
open VisitSpareRead VisitSpareSource
open VisitSubarrayCoordinates
open scoped MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

/-- Reduced physical coefficients; set ζ to one on the unchanged source row
and to zero on the unused enlarged rows. -/
def reduced {n : ℕ} (e ζ : Fin n → ℝ) (i : Fin n) : ℝ := ζ i * e i

theorem reduced_mass {n : ℕ} (e ζ : Fin n → ℝ)
    (hζ₀ : ∀ i, 0 ≤ ζ i) (hζ₁ : ∀ i, ζ i ≤ 1) :
    ∑ i, (reduced e ζ i)^2 ≤ ∑ i, (e i)^2 := by
  apply Finset.sum_le_sum
  intro i _
  rw [reduced, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [mul_nonneg (hζ₀ i) (sub_nonneg.mpr (hζ₁ i))])

theorem reduced_complement_complete {n d : ℕ} (e ζ : Fin n → ℝ)
    (he : ∑ i, (e i)^2 ≤ 1/128) (hζ₀ : ∀ i, 0≤ζ i) (hζ₁ : ∀ i, ζ i≤1) :
    let Q := lift (d:=d) (spareCompletion (reduced e ζ))
    Q.adjoint.comp Q = ContinuousLinearMap.id ℝ (Space d) := by
  exact lift_isometry _ (spareCompletion_unit _
    ((reduced_mass e ζ hζ₀ hζ₁).trans (he.trans (by norm_num))))

/-- The literal read on the enlarged array at β=1, including its restored spare. -/
theorem reduced_enlarged_V1 {n d : ℕ} (e ζ : Fin n → ℝ)
    (he : ∑ i, (e i)^2 ≤ 1/128) (hζ₀ : ∀ i, 0≤ζ i) (hζ₁ : ∀ i, ζ i≤1)
    (P : Space d) (ω : ArraySpace (n+1) d) :
    let Q := lift (d:=d) (spareCompletion (reduced e ζ))
    Q.adjoint (replaceProjection Q P ω) = P := by
  exact read_replacement _ (reduced_complement_complete e ζ he hζ₀ hζ₁) _ _

/-- The spare coordinate in the enlarged source is attenuated by precisely
r_β / ρ; all physical η coordinates remain unchanged before normalization. -/
theorem reduced_enlarged_spare_attenuation {n d : ℕ} (η : Fin n → ℝ)
    (hη : ∑ i, (η i)^2 ≤ 1/128) {p : ℝ} (hp : 10≤p) (P : Space d) :
    let β := precisionGain p
    let e := spareCompletion η
    let j := Fin.last n
    let a := spareGain e j β
    let Q := lift (d:=d) (observedColumn e j β)
    ((stdGaussian (ArraySpace (n+1) d)).prod (stdGaussian (Space d))).map
      (readAndComplement Q ∘ attenuateSample (lift e) (lift (basis j)) a (√(1-a^2)) P) =
        ((stdGaussian (Space d)).map (gainRead β (√(1-β^2)) P)).prod
          ((stdGaussian (ArraySpace (n+1) d)).map (remainder Q)) := by
  intro β e j a Q
  have h₁ : ∑ i,(η i)^2 ≤ 1 := hη.trans (by norm_num)
  have hn : 0 < 1-∑ i,(η i)^2 := by linarith
  have he : e j = √(1-∑ i,(η i)^2) := by simp [e,j,spareCompletion]
  have hR : 0 < e j := by rw [he]; exact Real.sqrt_pos.2 hn
  have hRlo : 127/128 ≤ (e j)^2 := by rw [he,Real.sq_sqrt hn.le]; linarith
  exact source_spare_law e j (spareCompletion_unit η h₁) hR hRlo hp P

theorem reduced_enlarged_spare_gain_exact {n : ℕ} (η : Fin n → ℝ)
    (hη : ∑ i,(η i)^2 ≤ 1/128) (β : ℝ) :
    spareGain (spareCompletion η) (Fin.last n) β =
      √(β^2-∑ i,(η i)^2) / √(1-∑ i,(η i)^2) := by
  unfold spareGain
  rw [show spareCompletion η (Fin.last n) = √(1-∑ i,(η i)^2) by
    simp [spareCompletion]]
  rw [Real.sq_sqrt (by linarith : 0 ≤ 1-∑ i,(η i)^2)]
  rw [show 1-(1-∑ i,(η i)^2) = ∑ i,(η i)^2 by ring]

/-- As in the original source, the enlarged array reads the indexed physical
Gaussian tape, and the attenuation uses one additional independent row. -/
theorem actual_indexed_reduced_spare_law {n d : ℕ} (η : Fin n → ℝ)
    (hη : ∑ i, (η i)^2 ≤ 1/128) (grid t : ℕ) {p : ℝ} (hp : 10≤p) (P : Space d) :
    let β := precisionGain p
    let e := spareCompletion η
    let j := Fin.last n
    let a := spareGain e j β
    let Q := lift (d:=d) (observedColumn e j β)
    ((baseMeasure d).prod (stdGaussian (Space d))).map
      (fun z => readAndComplement Q
        (attenuateSample (lift e) (lift (basis j)) a (√(1-a^2)) P
          (indexedArray grid t (n+1) z.1,z.2))) =
        ((stdGaussian (Space d)).map (gainRead β (√(1-β^2)) P)).prod
          ((stdGaussian (ArraySpace (n+1) d)).map (remainder Q)) := by
  intro β e j a Q
  let f := readAndComplement Q ∘ attenuateSample (lift e) (lift (basis j)) a (√(1-a^2)) P
  let g := Prod.map (indexedArray (d:=d) grid t (n+1)) (id : Space d → Space d)
  have hi : Measurable (indexedArray (d:=d) grid t (n+1)) := by
    unfold indexedArray source
    change Measurable (fun ω : Realization d => toLp 2 (fun ij : Fin (n+1) × Fin d => ω _))
    apply Measurable.comp (by fun_prop)
    exact measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  have hg : Measurable g := hi.prodMap measurable_id
  have hf : Measurable f := by
    unfold f readAndComplement attenuateSample replaceProjection
    fun_prop
  have hmap : ((baseMeasure d).prod (stdGaussian (Space d))).map g =
      (stdGaussian (ArraySpace (n+1) d)).prod (stdGaussian (Space d)) := by
    rw [← Measure.map_prod_map _ _ hi measurable_id, Measure.map_id,
      (indexedArray_standard (d:=d) grid t (n+1)).map_eq]
  change ((baseMeasure d).prod (stdGaussian (Space d))).map (f ∘ g) = _
  rw [← Measure.map_map hf hg,hmap]
  exact reduced_enlarged_spare_attenuation η hη hp P

/-- At the sampled length and actual indexed realization, the endpoint
read retrieves the true momentum, and the finite-precision read/complement
has the prescribed independent product law on the very same enlarged tape. -/
theorem actual_indexed_reduced_gain_law {d : ℕ}
    (grid H nw time : ℕ) (hgrid : 1 ≤ grid) (g₁ g₂ : ℝ)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ)
    (hζ₀ : ∀ i, 0 ≤ ζ i) (hζ₁ : ∀ i, ζ i ≤ 1)
    {p : ℝ} (hp : 10 ≤ p) (P : Space d) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let e := spareCompletion η
    let β := precisionGain p
    let j := Fin.last n
    let a := spareGain e j β
    let Q₁ := lift (d:=d) e
    let Q := lift (d:=d) (observedColumn e j β)
    (∀ ω : Realization d, Q₁.adjoint
      (replaceProjection Q₁ P (indexedArray grid time (n+1) ω)) = P) ∧
    a = √(β^2-∑ i,(η i)^2) / √(1-∑ i,(η i)^2) ∧
    (((baseMeasure d).prod (stdGaussian (Space d))).map
      (fun z => readAndComplement Q
        (attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) P
          (indexedArray grid time (n+1) z.1,z.2))) =
        ((stdGaussian (Space d)).map (gainRead β (√(1-β^2)) P)).prod
          ((stdGaussian (ArraySpace (n+1) d)).map (remainder Q))) := by
  intro n η e β j a Q₁ Q
  have hbase := paddedCoeff_mass grid H nw hgrid g₁ g₂
  have hη : ∑ i, (η i)^2 ≤ 1/128 :=
    (reduced_mass _ ζ hζ₀ hζ₁).trans hbase
  exact ⟨fun ω => reduced_enlarged_V1 _ ζ hbase hζ₀ hζ₁ P
        (indexedArray grid time (n+1) ω),
    reduced_enlarged_spare_gain_exact η hη β,
    actual_indexed_reduced_spare_law η hη grid time hp P⟩

/-- An actual indexed realization in the physical tape gives the Gaussian
array law even when the same retained observation is paired with the momentum
which generated it. This is a joint, rather than just marginal, identity. -/
theorem indexedArray_map_from_product {d n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (μ : Measure (Space d)) [SFinite μ] (grid time : ℕ)
    (f : Space d × ArraySpace n d → Y) (hf : Measurable f) :
    (μ.prod (baseMeasure d)).map (fun z => f (z.1, indexedArray grid time n z.2)) =
      (μ.prod (stdGaussian (ArraySpace n d))).map f := by
  let g := Prod.map (id : Space d → Space d) (indexedArray (d:=d) grid time n)
  have hi : Measurable (indexedArray (d:=d) grid time n) := by
    unfold indexedArray source
    change Measurable (fun ω : Realization d => toLp 2 (fun ij : Fin n × Fin d => ω _))
    apply Measurable.comp (by fun_prop)
    exact measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  have hg : Measurable g := measurable_id.prodMap hi
  have hmap : (μ.prod (baseMeasure d)).map g =
      μ.prod (stdGaussian (ArraySpace n d)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hi, Measure.map_id,
      (indexedArray_standard (d:=d) grid time n).map_eq]
  change (μ.prod (baseMeasure d)).map (f ∘ g) = _
  rw [← Measure.map_map hf hg, hmap]


end
end ColdStartV13.VisitReducedArrayGainGeometry


