import ColdStartV13.VisitSubarrayCoordinates
import ColdStartV13.VisitSpareSource

/-!
# Actual spare source followed by subarray compression

Remove any set of omitted physical rows. The remaining array and the
gain read have exactly their joint law in the smaller, spare-completed
array. This theorem starts with the actual indexed Gaussian source.
-/

namespace ColdStartV13.VisitSourceSubarray

open MeasureTheory ProbabilityTheory ContinuousLinearMap Finset WithLp Real
open VisitArrayConditioning VisitGaussianSupply VisitSparePhysical VisitSpareSource
open VisitSpareRead VisitSpareSubarray VisitSubarrayCoordinates VisitSpareAttenuation
open VisitRankOneGaussian VisitController

noncomputable section

theorem actual_observed_direction_unit {p : ℕ} (hp : 1 ≤ p) (H : ℕ) (g₁ g₂ : ℝ)
    {u : ℝ} (hu : 10 ≤ u) :
    ∑ k, (observedColumn (actualDirection p H g₁ g₂) (spareID p H) (precisionGain u) k)^2 = 1 := by
  let β := precisionGain u
  let e := actualDirection p H g₁ g₂
  let j := spareID p H
  obtain ⟨hR,hRlo,_⟩ := spareSize_budget hp H g₁ g₂
  change 0 < e j at hR
  change 127/128 ≤ (e j)^2 at hRlo
  have hD : 0 < 1+u := by linarith
  have hQ : 0 < u/(1+u) := div_pos (by linarith) hD
  have hβ0 : 0 < β := Real.sqrt_pos.mpr hQ
  have hβ2 : β^2=u/(1+u) := Real.sq_sqrt hQ.le
  have hβlow : 10/11 ≤ β^2 := by rw [hβ2]; exact (le_div_iff₀ hD).mpr (by linarith)
  have hGamma : 0 ≤ β^2-(1-(e j)^2) := by linarith
  have hSquare : (spareGain e j β)^2 = (β^2-(1-(e j)^2))/(e j)^2 := by
    unfold spareGain
    rw [div_pow,Real.sq_sqrt hGamma]
  change ∑ k, (observedColumn e j β k)^2 = 1
  simp only [observedColumn,div_pow,← sum_div,scaledSpare_normSq,
    show ∑ i, (e i)^2 = 1 from actualDirection_unit_sum hp H g₁ g₂,hSquare]
  field_simp [hβ0.ne',hR.ne']
  ring

private theorem read_as_complement {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (Q : F →L[ℝ] E) (R : E →L[ℝ] H) (z : E) :
    readKeep Q R z =
      (fun v : F × E => (v.1,R v.2+(R.comp Q) v.1)) (readAndComplement Q z) := by
  unfold readKeep readAndComplement
  simp only [remainder,sub_apply,id_apply,comp_apply,map_sub,sub_add_cancel]

theorem source_compressed_gain_read {p d n : ℕ} (hp : 1 ≤ p)
    (H t : ℕ) (g₁ g₂ : ℝ) {u : ℝ} (hu : 10 ≤ u) (P : Vec d)
    (i : Fin n ↪ Fin (actualCount p H)) :
    let β := precisionGain u
    let e := observedColumn (actualDirection p H g₁ g₂) (spareID p H) β
    let e' := spareCompletion (fun k => e (i k))
    ((baseMeasure d).prod (stdGaussian (Space d))).map
      (readKeep (lift e) (keep i) ∘ physicalSpareReveal p H t g₁ g₂ u P) =
      ((stdGaussian (ArraySpace (n+1) d)).prod (stdGaussian (Space d))).map
        (readKeep (lift e') (keep (Fin.castSuccEmb (n:=n))) ∘
          canonicalGainSample (lift e') β (√(1-β^2)) (toLp 2 P)) := by
  dsimp only
  let β := precisionGain u
  let e := observedColumn (actualDirection p H g₁ g₂) (spareID p H) β
  let Q := lift (d:=d) e
  let R := keep (d:=d) i
  let m := actualCount p H
  let U := Space d
  let E := ArraySpace m d
  let K := ArraySpace n d
  let φ := fun v : U × E => (v.1,R v.2+(R.comp Q) v.1)
  have hφ : Measurable φ := by unfold φ; fun_prop
  have hΘ : Measurable (physicalSpareReveal p H t g₁ g₂ u P) := by
    unfold physicalSpareReveal attenuateSample replaceProjection
    have hi : Measurable (indexedArray (d:=d) p t m) := by
      unfold indexedArray source
      change Measurable (fun ω : Realization d => toLp 2 (fun ij : Fin m × Fin d => ω _))
      apply Measurable.comp (by fun_prop)
      exact measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    fun_prop
  have hRead : Measurable (readAndComplement Q) := by unfold readAndComplement; fun_prop
  have he : ∑ k, (e k)^2 = 1 := actual_observed_direction_unit hp H g₁ g₂ hu
  have hE : readKeep Q R = φ ∘ readAndComplement Q := funext (read_as_complement Q R)
  change ((baseMeasure d).prod (stdGaussian U)).map
    (readKeep Q R ∘ physicalSpareReveal p H t g₁ g₂ u P) = _
  rw [hE,Function.comp_assoc,← Measure.map_map hφ (hRead.comp hΘ)]
  rw [sourceSpare_read_complement hp H t g₁ g₂ hu P]
  change (((stdGaussian U).map (gainRead β (√(1-β^2)) (toLp 2 P))).prod
    ((stdGaussian E).map (remainder Q))).map φ = _
  have hr := Measure.map_map R.continuous.measurable (remainder Q).continuous.measurable
    (μ:=stdGaussian E)
  have hc := canonical_read_keep Q R (lift_isometry _ he) β (√(1-β^2)) (toLp 2 P)
  have hprod : (((stdGaussian U).map (gainRead β (√(1-β^2)) (toLp 2 P))).prod
      ((stdGaussian E).map (R.comp (remainder Q)))).map
        (fun z : U × K => (z.1,z.2+(R.comp Q) z.1)) =
      (((stdGaussian U).map (gainRead β (√(1-β^2)) (toLp 2 P))).prod
        ((stdGaussian E).map (remainder Q))).map φ := by
    change (((stdGaussian E).map (remainder Q)).map R) =
      (stdGaussian E).map (R.comp (remainder Q)) at hr
    have hmap := Measure.map_prod_map (f:=(id : U → U))
      ((stdGaussian U).map (gainRead β (√(1-β^2)) (toLp 2 P)))
      ((stdGaussian E).map (remainder Q)) measurable_id R.continuous.measurable
    rw [Measure.map_id] at hmap
    rw [← hr,hmap,Measure.map_map (by fun_prop) (measurable_id.prodMap R.continuous.measurable)]
    rfl
  rw [hprod] at hc
  rw [← hc]
  exact compressed_gain_read i e he β (√(1-β^2)) (toLp 2 P)

end
end ColdStartV13.VisitSourceSubarray
