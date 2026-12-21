import ColdStartV13.VisitSparePhysical

/-! A zero-gain fresh W row remains untouched by the full projection and
the spare attenuation. Its Gaussian law is independent of the analytical
momentum observation, not just uncorrelated with it. -/
namespace ColdStartV13.VisitZeroGainFreshness
open MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open VisitArrayConditioning VisitRankOneGaussian VisitSpareAttenuation VisitSparePhysical
noncomputable section

theorem adjoint_basis_of_zero {m d : ℕ} (e : Fin m → ℝ) (i : Fin m)
    (he : e i = 0) (w : Space d) :
    (lift e).adjoint (lift (basis i) w) = 0 := by
  ext k
  rw [adjoint_apply_coord]
  simp [lift_apply, basis, he, ite_mul, mul_ite]

theorem replace_add_zero_row {m d : ℕ} (e : Fin m → ℝ) (i : Fin m)
    (he : e i = 0) (w P : Space d) (z : ArraySpace m d) :
    replaceProjection (lift e) P (z+lift (basis i) w) =
      replaceProjection (lift e) P z+lift (basis i) w := by
  simp only [replaceProjection, map_add, adjoint_basis_of_zero e i he, add_zero]
  abel

theorem shrink_basis_ne {m d : ℕ} {i j : Fin m} (hij : i ≠ j) (r : ℝ) (w : Space d) :
    shrink (lift (basis j)) r (lift (basis i) w) = lift (basis i) w := by
  have h0 : (lift (basis j)).adjoint (lift (basis i) w) = 0 :=
    adjoint_basis_of_zero _ _ (by simp [basis,hij]) _
  simp [shrink, remainder, h0]

theorem attenuate_add_zero_row {m d : ℕ} (e : Fin m → ℝ) {i j : Fin m}
    (he : e i = 0) (hij : i ≠ j) (r s : ℝ) (w P G : Space d) (z : ArraySpace m d) :
    attenuateSample (lift e) (lift (basis j)) r s P (z+lift (basis i) w,G) =
      attenuateSample (lift e) (lift (basis j)) r s P (z,G)+lift (basis i) w := by
  simp only [attenuateSample, replace_add_zero_row e i he, map_add, shrink_basis_ne hij]
  abel

theorem attenuated_zero_row_preserved {m d : ℕ} (e : Fin m → ℝ) {i j : Fin m}
    (he : e i = 0) (hij : i ≠ j) (r s : ℝ) (P G : Space d) (z : ArraySpace m d)
    (k : Fin d) :
    (attenuateSample (lift e) (lift (basis j)) r s P (z,G)) (i,k) = z (i,k) := by
  unfold attenuateSample shrink remainder replaceProjection
  simp [lift_apply, basis, hij, he, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]

theorem momentum_read_ignores_zero_row {m d : ℕ} (e : Fin m → ℝ) {i j : Fin m}
    (he : e i = 0) (hij : i ≠ j) (β r s : ℝ) (w P G : Space d) (z : ArraySpace m d) :
    let V := fun y : ArraySpace m d => (lift (observedColumn e j β)).adjoint
      (attenuateSample (lift e) (lift (basis j)) r s P (y,G))
    V (z+lift (basis i) w) = V z := by
  intro V
  change (lift (observedColumn e j β)).adjoint
      (attenuateSample (lift e) (lift (basis j)) r s P (z+lift (basis i) w,G)) = V z
  rw [attenuate_add_zero_row e he hij, map_add, adjoint_basis_of_zero]
  · exact add_zero _
  · simp [observedColumn, scaledSpare, hij, he]

theorem momentum_read_independent_zero_row {m d : ℕ} (e : Fin m → ℝ) {i j : Fin m}
    (he : e i = 0) (hij : i ≠ j) (β r s : ℝ) (P G : Space d) :
    let V := fun y : ArraySpace m d => (lift (observedColumn e j β)).adjoint
      (attenuateSample (lift e) (lift (basis j)) r s P (y,G))
    IndepFun (lift (basis i)).adjoint V (stdGaussian (ArraySpace m d)) := by
  intro V
  let K : Space d →L[ℝ] ArraySpace m d := lift (basis i)
  have hK : K.adjoint.comp K = ContinuousLinearMap.id ℝ (Space d) :=
    lift_isometry _ (basis_unit i)
  have hV : Measurable V := by unfold V attenuateSample replaceProjection; fun_prop
  have h := (projection_indep_remainder K hK).comp measurable_id hV
  have heq (z : ArraySpace m d) : V (remainder K z) = V z := by
    have h' := momentum_read_ignores_zero_row e he hij β r s (-(K.adjoint z)) P G z
    change V (z+K (-(K.adjoint z))) = V z at h'
    simpa only [map_neg,← sub_eq_add_neg, remainder, sub_apply, id_apply, comp_apply] using h'
  exact h.congr (.of_forall fun _ => rfl) (.of_forall heq)

/-- Erasing W leaves every other physical row unchanged. Hence any ancestral
observation built from other rows can be included in the retained data. -/
theorem remainder_basis_other {m d : ℕ} {i j : Fin m} (hij : j ≠ i)
    (z : ArraySpace m d) (k : Fin d) :
    remainder (lift (basis i)) z (j,k) = z (j,k) := by
  simp [remainder, lift_apply, basis, hij, PiLp.sub_apply]

/-- The fresh row is independent jointly of the momentum observation and
any measurable side information carried by the other physical rows. -/
theorem momentum_and_side_independent_zero_row {m d : ℕ} {Y : Type*} [MeasurableSpace Y]
    (e : Fin m → ℝ) {i j : Fin m}
    (he : e i = 0) (hij : i ≠ j) (β r s : ℝ) (P G : Space d)
    {A : ArraySpace m d → Y} (hA : Measurable A) :
    let K : Space d →L[ℝ] ArraySpace m d := lift (basis i)
    let V := fun y : ArraySpace m d => (lift (observedColumn e j β)).adjoint
      (attenuateSample (lift e) (lift (basis j)) r s P (y,G))
    IndepFun K.adjoint (fun z => (V z,A (remainder K z))) (stdGaussian (ArraySpace m d)) := by
  intro K V
  have hK : K.adjoint.comp K = ContinuousLinearMap.id ℝ (Space d) :=
    lift_isometry _ (basis_unit i)
  have hV : Measurable V := by unfold V attenuateSample replaceProjection; fun_prop
  have h := (projection_indep_remainder K hK).comp measurable_id (hV.prodMk hA)
  have heq (z : ArraySpace m d) : V (remainder K z) = V z := by
    have h' := momentum_read_ignores_zero_row e he hij β r s (-(K.adjoint z)) P G z
    change V (z+K (-(K.adjoint z))) = V z at h'
    simpa only [map_neg,← sub_eq_add_neg, remainder, sub_apply, id_apply, comp_apply] using h'
  exact h.congr (.of_forall fun _ => rfl) (.of_forall fun z => by
    change (V (remainder K z),A (remainder K z)) = (V z,A (remainder K z))
    rw [heq])


/-- With independent upstream randomness (position, momentum and the new
spare innovation), the erased W-row tape factors as an exact product. -/
theorem zero_row_product_with_upstream {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (i : Fin m) :
    let K : Space d →L[ℝ] ArraySpace m d := lift (basis i)
    let γ := stdGaussian (ArraySpace m d)
    (γ.prod ρ).map (fun z => (K.adjoint z.1,(remainder K z.1,z.2))) =
      (stdGaussian (Space d)).prod ((γ.map (remainder K)).prod ρ) := by
  intro K γ
  let k := fun z : ArraySpace m d => (K.adjoint z,remainder K z)
  let M : (Space d × ArraySpace m d) × Ω ≃ᵐ Space d × (ArraySpace m d × Ω) :=
    MeasurableEquiv.prodAssoc
  let T := Prod.map k (id : Ω → Ω)
  have hK : K.adjoint.comp K = ContinuousLinearMap.id ℝ (Space d) :=
    lift_isometry _ (basis_unit i)
  have hk : Measurable k := K.adjoint.continuous.measurable.prodMk
    (remainder K).continuous.measurable
  have h := (projection_indep_remainder K hK).map_prod_eq_prod_map_map
    K.adjoint.continuous.aemeasurable (remainder K).continuous.aemeasurable
  have hId := projection_stdGaussian K hK
  have hP : (γ.prod ρ).map T =
      ((stdGaussian (Space d)).prod (γ.map (remainder K))).prod ρ := by
    rw [← Measure.map_prod_map _ _ hk measurable_id, Measure.map_id]
    rw [h,hId]
  change (γ.prod ρ).map (M ∘ T) = _
  rw [← Measure.map_map M.measurable (hk.prodMap measurable_id), hP]
  exact (measurePreserving_prodAssoc _ _ _).map_eq

/-- The same product law with a genuine random entering position/prior,
spare innovation, and arbitrary side information rendered from non-W rows. -/
theorem fresh_W_with_actual_momentum {m d : ℕ} {Ω Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (e : Fin m → ℝ) {i j : Fin m} (he : e i = 0) (hij : i ≠ j) (β r s : ℝ)
    {P G : Ω → Space d} (hP : Measurable P) (hG : Measurable G)
    {A : ArraySpace m d × Ω → Y} (hA : Measurable A) :
    let K : Space d →L[ℝ] ArraySpace m d := lift (basis i)
    let γ := stdGaussian (ArraySpace m d)
    let V := fun z : ArraySpace m d × Ω =>
      (lift (observedColumn e j β)).adjoint
        (attenuateSample (lift e) (lift (basis j)) r s (P z.2) (z.1,G z.2))
    let side := fun z : ArraySpace m d × Ω => (V z,A (remainder K z.1,z.2))
    (γ.prod ρ).map (fun z => (K.adjoint z.1,side z)) =
      (stdGaussian (Space d)).prod ((γ.prod ρ).map side) := by
  intro K γ V side
  have hVm : Measurable V := by unfold V attenuateSample replaceProjection; fun_prop
  let B := fun z : ArraySpace m d × Ω => (V z,A z)
  have hB : Measurable B := hVm.prodMk hA
  let T := fun z : ArraySpace m d × Ω => (K.adjoint z.1,(remainder K z.1,z.2))
  have hT : Measurable T := by unfold T; fun_prop
  have hEq (z : ArraySpace m d × Ω) : V (remainder K z.1,z.2) = V z := by
    have h' := momentum_read_ignores_zero_row e he hij β r s (-(K.adjoint z.1))
      (P z.2) (G z.2) z.1
    change V (z.1+K (-(K.adjoint z.1)),z.2) = V z at h'
    simpa only [map_neg,← sub_eq_add_neg, remainder, sub_apply, id_apply, comp_apply] using h'
  have hSide : side = B ∘ Prod.map (remainder K) (id : Ω → Ω) := by
    funext z
    change (V z,A (remainder K z.1,z.2)) = (V (remainder K z.1,z.2),A (remainder K z.1,z.2))
    rw [hEq]
  have hF : (fun z : ArraySpace m d × Ω => (K.adjoint z.1,side z)) =
      Prod.map (id : Space d → Space d) B ∘ T := by
    funext z
    change (K.adjoint z.1,(V z,A (remainder K z.1,z.2))) =
      (K.adjoint z.1,(V (remainder K z.1,z.2),A (remainder K z.1,z.2)))
    rw [hEq]
  rw [hF, ← Measure.map_map (measurable_id.prodMap hB) hT, zero_row_product_with_upstream ρ i,
    ← Measure.map_prod_map _ _ measurable_id hB, Measure.map_id, hSide,
    ← Measure.map_map hB ((remainder K).continuous.measurable.prodMap measurable_id),
    ← Measure.map_prod_map _ _ (remainder K).continuous.measurable measurable_id, Measure.map_id]


end
end ColdStartV13.VisitZeroGainFreshness
