import ColdStartV13.VisitLiveGaussianStep
import ColdStartV13.VisitPathAccuracy

/-! Normalize the actual signed reference tape of a physical visit
while retaining its already supplied G. Independence is asserted
only after forgetting G from the center history, never relative to
the full retained (history,G) itself. -/
namespace ColdStartV13.FreshPhysicalPick
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitLiveGaussianStep ColdStartV13.VisitPathAccuracy
open ColdStartV13.VisitGaussianBlocks ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitShiftVariance ColdStartV13.VisitController ColdStartV13.VisitStorageBridge
noncomputable section

set_option maxHeartbeats 320000 in
/-- Input product is the actual pre-G history, retained standard G,
fresh raw shift and disjoint reference tapes. The output is the
original center together with its normalized signed shift and the
same G. Only the previously checked conditional reference law is
needed. -/
theorem source_physical_pick {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] {A K s d n : ℕ}
    {cfg : Config (s*A) d} (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K) (hd : n+1<K/2)
    {S : Fin cfg.row.refs.length→Type*} [∀ i, MeasurableSpace (S i)]
    (ν : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (ν i)]
    (Cref : ∀ i, ((T×Space d)×Space d)→S i→Space d)
    (hc : ∀ i, Measurable (Function.uncurry (Cref i)))
    (hRef : ∀ᵐ t ∂((μ.prod (stdGaussian (Space d))).prod (stdGaussian (Space d))),
      ∀ i, Measure.map (Cref i t) (ν i)=stdGaussian (Space d))
    (x : T→Space d) (hx : Measurable x) :
    let g := stdGaussian (Space d)
    let W := referenceProjection (ColdStartV13.Precision.q A K) (K/2-(n+2)) cfg ∘ packingWithFirst
    MeasurePreserving (fun t : ((T×Space d)×Space d)×(∀ i,S i) =>
        (x t.1.1.1,(W (t.1.2,fun i=>Cref i t.1 (t.2 i)),t.1.1.2)))
      (((μ.prod g).prod g).prod (Measure.pi ν)) ((μ.map x).prod (gaussianPair (Space d))) := by
  intro g W
  let P := fun t : ((T×Space d)×Space d)×(∀ i,S i) =>
    (t.1.1,W (t.1.2,fun i=>Cref i t.1 (t.2 i)))
  let e : ((T×Space d)×Space d) ≃ᵐ T×(Space d×Space d) := MeasurableEquiv.prodAssoc
  let M : T×(Space d×Space d) → Space d×(Space d×Space d) := Prod.map x Prod.swap
  have hW : Measurable W := by
    unfold W packingWithFirst
    exact (ContinuousLinearMap.continuous _).measurable.comp
      ((measurable_blockPacking _ _).comp (MeasurableEquiv.piFinSuccAbove _ _).symm.measurable)
  have hP : Measurable P := by
    apply (measurable_fst.comp measurable_fst).prodMk
    apply hW.comp ((measurable_snd.comp measurable_fst).prodMk _)
    apply Measurable.of_eval
    intro i
    exact (hc i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hM : Measurable M := hx.prodMap measurable_swap
  change MeasurePreserving ((M ∘ e) ∘ P) _ _
  refine ⟨(hM.comp e.measurable).comp hP,?_⟩
  have hPmap : (((μ.prod g).prod g).prod (Measure.pi ν)).map P = (μ.prod g).prod g :=
    source_reference_joint (μ.prod g) live hA hK hdy hcut hd ν Cref hc hRef
  rw [← Measure.map_map (hM.comp e.measurable) hP,hPmap,
    ← Measure.map_map hM e.measurable,
    (measurePreserving_prodAssoc μ g g).map_eq]
  change (μ.prod (g.prod g)).map (Prod.map x Prod.swap) = _
  rw [← Measure.map_prod_map _ _ hx measurable_swap,(Measure.measurePreserving_swap (μ:=g) (ν:=g)).map_eq]
  rfl

end
end ColdStartV13.FreshPhysicalPick

#print axioms ColdStartV13.FreshPhysicalPick.source_physical_pick
