import ColdStartV13.VisitGaussianBlocks

/-! One adaptive reference step at an actual live controller row.
Reference returns are normalized on the same fresh subtree tapes as in
the source. Their law at each entry state remains the induction premise. -/
namespace ColdStartV13.VisitLiveGaussianStep

open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitShiftVariance
open ColdStartV13.VisitGaussianBlocks ColdStartV13.VisitAdaptiveIndependence
open ColdStartV13.VisitController ColdStartV13.VisitStorageBridge
open MeasureTheory ProbabilityTheory

noncomputable section

variable {H : Type*} [MeasurableSpace H]

/-- The reference-output laws may be verified by induction separately at
each entry state. With the exact source coefficient normalization, the
composed shift innovation is standard and independent of that state. -/
theorem source_reference_joint (μ : Measure H) [SFinite μ] {A K s d n : ℕ}
    {cfg : Config (s*A) d} (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K) (hd : n+1<K/2)
    {S : Fin cfg.row.refs.length → Type*} [∀ i, MeasurableSpace (S i)]
    (ν : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (ν i)]
    (Cref : ∀ i, (H×Space d) → S i → Space d)
    (hc : ∀ i, Measurable (Function.uncurry (Cref i)))
    (hRef : ∀ᵐ t ∂(μ.prod (stdGaussian (Space d))),
      ∀ i, Measure.map (Cref i t) (ν i)=stdGaussian (Space d)) :
    let g := stdGaussian (Space d)
    let W := referenceProjection (Precision.q A K) (K/2-(n+2)) cfg ∘ packingWithFirst
    Measure.map (fun t : (H×Space d)×(∀ i,S i) =>
      (t.1.1,W (t.1.2,fun i=>Cref i t.1 (t.2 i)))) ((μ.prod g).prod (Measure.pi ν)) =
      μ.prod g := by
  intro g W
  let F := fun t : (H×Space d)×(∀ i,S i) => (t.1,fun i=>Cref i t.1 (t.2 i))
  have hF : Measurable F := by
    apply measurable_fst.prodMk
    apply Measurable.of_eval
    intro i
    exact (hc i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hFac := adaptive_child_map (μ.prod g) ν (fun _=>g) Cref hc hRef
  let e : ((H×Space d)×(Fin cfg.row.refs.length → Space d)) ≃ᵐ
      H×(Space d×(Fin cfg.row.refs.length → Space d)) := MeasurableEquiv.prodAssoc
  let G := Prod.map (id : H→H) W
  have hW : Measurable W := by
    unfold W packingWithFirst
    exact (ContinuousLinearMap.continuous _).measurable.comp
      ((measurable_blockPacking _ _).comp (MeasurableEquiv.piFinSuccAbove _ _).symm.measurable)
  have hG : Measurable G := measurable_id.prodMap hW
  change Measure.map ((G ∘ e) ∘ F) ((μ.prod g).prod (Measure.pi ν)) = _
  rw [← Measure.map_map (hG.comp e.measurable) hF,hFac,← Measure.map_map hG e.measurable]
  rw [(measurePreserving_prodAssoc μ g (Measure.pi (fun _ : Fin cfg.row.refs.length => g))).map_eq]
  change Measure.map (Prod.map id W) (μ.prod (g.prod (Measure.pi (fun _ : Fin cfg.row.refs.length => g)))) = _
  rw [← Measure.map_prod_map _ _ measurable_id hW,Measure.map_id]
  exact congrArg (μ.prod ·) (live_shift_from_independent_blocks live hA hK hdy hcut hd)

/-- For an auxiliary visit a separate fresh Gaussian G is read after
the reference block. The exact input pair of the source skew clock is
therefore independent of the whole entry state. In a physical visit,
where G is retained in the history instead, use `source_reference_joint`. -/
theorem source_reference_and_gain_joint (μ : Measure H) [SFinite μ] {A K s d n : ℕ}
    {cfg : Config (s*A) d} (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K) (hd : n+1<K/2)
    {S : Fin cfg.row.refs.length → Type*} [∀ i, MeasurableSpace (S i)]
    (ν : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (ν i)]
    (Cref : ∀ i, (H×Space d) → S i → Space d)
    (hc : ∀ i, Measurable (Function.uncurry (Cref i)))
    (hRef : ∀ᵐ t ∂(μ.prod (stdGaussian (Space d))),
      ∀ i, Measure.map (Cref i t) (ν i)=stdGaussian (Space d)) :
    let g := stdGaussian (Space d)
    let W := referenceProjection (Precision.q A K) (K/2-(n+2)) cfg ∘ packingWithFirst
    Measure.map (fun t : ((H×Space d)×(∀ i,S i))×Space d =>
      (t.1.1.1,(W (t.1.1.2,fun i=>Cref i t.1.1 (t.1.2 i)),t.2)))
      (((μ.prod g).prod (Measure.pi ν)).prod g) = μ.prod (g.prod g) := by
  intro g W
  let F := fun t : (H×Space d)×(∀ i,S i) =>
    (t.1.1,W (t.1.2,fun i=>Cref i t.1 (t.2 i)))
  have hF : Measurable F := by
    have hW : Measurable W := by
      unfold W packingWithFirst
      exact (ContinuousLinearMap.continuous _).measurable.comp
        ((measurable_blockPacking _ _).comp (MeasurableEquiv.piFinSuccAbove _ _).symm.measurable)
    apply (measurable_fst.comp measurable_fst).prodMk
    apply hW.comp ((measurable_snd.comp measurable_fst).prodMk _)
    apply Measurable.of_eval
    intro i
    exact (hc i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  let e : ((H×Space d)×Space d) ≃ᵐ H×(Space d×Space d) := MeasurableEquiv.prodAssoc
  change Measure.map (e ∘ Prod.map F id) (((μ.prod g).prod (Measure.pi ν)).prod g) = _
  rw [← Measure.map_map e.measurable (hF.prodMap measurable_id),← Measure.map_prod_map _ _ hF measurable_id,
    source_reference_joint μ live hA hK hdy hcut hd ν Cref hc hRef,Measure.map_id]
  exact (measurePreserving_prodAssoc μ g g).map_eq


/-- Entire conditional one-node law, starting from disjoint raw tapes
rather than already calibrated W. The two subtree laws are the upper
induction inputs; no independence of the transformed returns is assumed. -/
theorem source_auxiliary_from_raw_groups (μ : Measure H) [SFinite μ] {A K s d n : ℕ}
    {cfg : Config (s*A) d} (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K) (hd : n+1<K/2)
    {S : Fin cfg.row.refs.length → Type*} [∀ i, MeasurableSpace (S i)]
    (ν : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (ν i)]
    (Cref : ∀ i, (H×Space d) → S i → Space d)
    (hc : ∀ i, Measurable (Function.uncurry (Cref i)))
    (hRef : ∀ᵐ t ∂(μ.prod (stdGaussian (Space d))),
      ∀ i, Measure.map (Cref i t) (ν i)=stdGaussian (Space d))
    {O : VisitGrid.Clock (s*A) → Type*} [∀ i, MeasurableSpace (O i)]
    (νout : ∀ i, Measure (O i)) [∀ i, IsProbabilityMeasure (νout i)]
    (Ψ : H → (Space d × Space d) → (Space d × Space d))
    (hΨ : Measurable (Function.uncurry Ψ))
    (hSkew : ∀ᵐ h ∂μ, Measure.map (Ψ h) ((stdGaussian (Space d)).prod (stdGaussian (Space d))) =
      (stdGaussian (Space d)).prod (stdGaussian (Space d)))
    (Cout : ∀ i, (H × (Space d × Space d)) → O i → Space d)
    (ho : ∀ i, Measurable (Function.uncurry (Cout i)))
    (hOut : ∀ᵐ t ∂(μ.prod ((stdGaussian (Space d)).prod (stdGaussian (Space d)))),
      ∀ i, Measure.map (Cout i t) (νout i) = stdGaussian (Space d)) :
    let g := stdGaussian (Space d)
    let W := referenceProjection (Precision.q A K) (K/2-(n+2)) cfg ∘ packingWithFirst
    let raw := fun t : ((H×Space d)×(∀ i,S i))×Space d =>
      (t.1.1.1,(W (t.1.1.2,fun i=>Cref i t.1.1 (t.1.2 i)),t.2))
    Measure.map (fun t : (((H×Space d)×(∀ i,S i))×Space d)×(∀ i,O i) =>
      let e := raw t.1
      (e.1,sourceReturnProjection (s*A) d (K/2-(n+2))
        ((Ψ e.1 e.2).2,fun i => Cout i e (t.2 i))))
      ((((μ.prod g).prod (Measure.pi ν)).prod g).prod (Measure.pi νout)) = μ.prod g := by
  intro g W raw
  have hg : IsProbabilityMeasure g := by dsimp [g]; infer_instance
  have hsg : SFinite (μ.prod g) := inferInstance
  have hsv : SFinite ((μ.prod g).prod (Measure.pi ν)) := inferInstance
  have hsf : SFinite (((μ.prod g).prod (Measure.pi ν)).prod g) := inferInstance
  have hRaw := source_reference_and_gain_joint μ live hA hK hdy hcut hd ν Cref hc hRef
  have hW : Measurable W := by
    unfold W packingWithFirst
    exact (ContinuousLinearMap.continuous _).measurable.comp
      ((measurable_blockPacking _ _).comp (MeasurableEquiv.piFinSuccAbove _ _).symm.measurable)
  have hRawMeas : Measurable raw := by
    apply ((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
    apply Measurable.prodMk _ measurable_snd
    apply hW.comp
    apply ((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk
    apply Measurable.of_eval
    intro i
    exact (hc i).comp (((measurable_fst.comp measurable_fst)).prodMk
      (((measurable_pi_apply i).comp measurable_snd).comp measurable_fst))
  let Y := fun t : (H×(Space d×Space d))×(∀ i,O i) =>
    (t.1.1,sourceReturnProjection (s*A) d (K/2-(n+2))
      ((Ψ t.1.1 t.1.2).2,fun i => Cout i t.1 (t.2 i)))
  have hY : Measurable Y := by
    apply (measurable_fst.comp measurable_fst).prodMk
    apply (measurable_sourceReturnProjection _ _ _).comp
    apply (measurable_snd.comp (hΨ.comp measurable_fst)).prodMk
    apply Measurable.of_eval
    intro i
    exact (ho i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  change Measure.map (Y ∘ Prod.map raw id) _ = _
  rw [← Measure.map_map hY (hRawMeas.prodMap measurable_id),← Measure.map_prod_map _ _ hRawMeas measurable_id]
  rw [hRaw,Measure.map_id]
  exact source_one_auxiliary_joint μ (s*A) d (K/2-(n+2)) νout Ψ hΨ hSkew Cout ho hOut

end
end ColdStartV13.VisitLiveGaussianStep
