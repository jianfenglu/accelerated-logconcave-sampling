import ColdStartV13.VisitSparePhysical

namespace ColdStartV13.VisitReducedSpareLaw
open Real MeasureTheory ProbabilityTheory WithLp
open VisitArrayConditioning VisitSparePhysical VisitSpareRead VisitSpareAttenuation VisitRankOneGaussian
noncomputable section

/-- The actual one-coordinate spare attenuation law for any unit physical
column, including the enlarged column with reduced G and zero W entries. -/
theorem source_spare_law {m d : ℕ} (e : Fin m → ℝ) (j : Fin m)
    (hE : ∑ i, (e i)^2 = 1) (hR : 0 < e j) (hRlo : 127/128 ≤ (e j)^2)
    {u : ℝ} (hu : 10 ≤ u) (P : Space d) :
    let β := precisionGain u
    let a := spareGain e j β
    let Q := lift (d:=d) (observedColumn e j β)
    ((stdGaussian (ArraySpace m d)).prod (stdGaussian (Space d))).map
      (readAndComplement Q ∘ attenuateSample (lift e) (lift (basis j)) a (√(1-a^2)) P) =
        ((stdGaussian (Space d)).map (gainRead β (√(1-β^2)) P)).prod
          ((stdGaussian (ArraySpace m d)).map (remainder Q)) := by
  dsimp only
  let β := precisionGain u
  let a := spareGain e j β
  let Q := lift (d:=d) (observedColumn e j β)
  have hD : 0 < 1+u := by linarith
  have hβratio : 0 < u/(1+u) := div_pos (by linarith) hD
  have hβ : 0 < β := sqrt_pos.mpr hβratio
  have hβsq : β^2 = u/(1+u) := sq_sqrt hβratio.le
  have hβlo : 10/11 ≤ β^2 := by rw [hβsq]; apply (le_div_iff₀ hD).2; linarith
  have hβhi : β^2 ≤ 1 := by rw [hβsq]; apply (div_le_iff₀ hD).2; linarith
  have hΓ : 0≤β^2-(1-(e j)^2) := by linarith
  have hSp : 0 < (e j)^2 := pow_pos hR _
  have hSquare : a^2 = (β^2-(1-(e j)^2))/(e j)^2 := by
    unfold a spareGain
    rw [div_pow,sq_sqrt hΓ]
  have ha : a^2 ≤ 1 := by
    rw [hSquare]
    exact (div_le_iff₀ hSp).mpr (by linarith)
  have hQ : ∑ i, (observedColumn e j β i)^2 = 1 := by
    simp only [observedColumn,div_pow,← Finset.sum_div,scaledSpare_normSq,hE]
    rw [show spareGain e j β ^ 2 = _ from hSquare]
    field_simp [hβ.ne',hR.ne']
    ring
  apply spare_read_complement_law _ _ _ (lift_isometry _ hE)
    (lift_isometry _ (basis_unit j)) (lift_isometry _ hQ)
  · rw [Real.sq_sqrt (sub_nonneg.mpr ha)]
    ring
  · rw [Real.sq_sqrt (sub_nonneg.mpr hβhi)]
    ring
  · rw [column_after_shrink]
    ext x ij
    rw [lift_apply]
    change scaledSpare e j a ij.1*x ij.2 = β*(observedColumn e j β ij.1*x ij.2)
    unfold observedColumn a
    have hβN : β ≠ 0 := hβ.ne'
    field_simp [hβN]

end
end ColdStartV13.VisitReducedSpareLaw

