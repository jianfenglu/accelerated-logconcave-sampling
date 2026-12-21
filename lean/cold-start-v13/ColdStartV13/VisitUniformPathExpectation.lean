import ColdStartV13.VisitFixedMomentDCT
import ColdStartV13.VisitRelativePairUniform
import ColdStartV13.VisitPathMaterialPair
namespace ColdStartV13.VisitUniformPathExpectation
open Set Filter MeasureTheory
open scoped Topology
open ColdStartV13.ExponentialSquareMoment ColdStartV13.VisitGainLocalBounds ColdStartV13.VisitFamilyPoly
open ColdStartV13.VisitRelativePairUniform ColdStartV13.VisitRelativePairAdjoint ColdStartV13.VisitEulerianDensityPair
open ColdStartV13.VisitMovingPairMaterial
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 900000
/-- Localized differentiation of the physical pushforward: both the test
and its material derivative are integrated on the original fixed law. -/
theorem expect (μ : Measure E) [IsFiniteMeasure μ] (hm : HasMoment μ)
    (I : Set ℝ) (hI : IsOpen I) (C : ℝ→E→E) (p q : ℝ→E→ℝ) (L : ℝ×E→ℝ) (B V : ℝ→E→E)
    (u v : ℝ→E) (t : ℝ) (ht : t∈I) (hu : ContDiffAt ℝ 1 u t) (hv : ContDiffAt ℝ 1 v t)
    (hC : Family (fun s : I=>C s.val)) (hcon : ∀s∈I,Continuous (C s))
    (hF : Fields (fun s : I=>p s.val) (fun s : I=>q s.val) (fun s : I=>slice L s.val)
      (fun s : I=>B s.val) (fun s : I=>V s.val))
    (hc : ∀s∈I,Continuous (fun x=>test L u v (s,x)))
    (hInt : Integrable (pre (p t) (q t) (slice L t) (B t) (V t) (u t) (deriv u t) (v t) (deriv v t)) (μ.map (C t)))
    (hDer : ∀s∈I,HasDerivAt u (deriv u s) s→HasDerivAt v (deriv v s) s→∀x,
      HasDerivAt (fun r=>test L u v (r,C r x))
        (pre (p s) (q s) (slice L s) (B s) (V s) (u s) (deriv u s) (v s) (deriv v s) (C s x)) s) :
    HasDerivAt (fun s=>∫ x,test L u v (s,x) ∂μ.map (C s))
      (∫ x,pre (p t) (q t) (slice L t) (B t) (V t) (u t) (deriv u t) (v t) (deriv v t) x ∂μ.map (C t)) t := by
  obtain ⟨A,hA,hU⟩ := local_bounds u t hu
  obtain ⟨K,hK,hV⟩ := local_bounds v t hv
  let D := {s | s∈I ∧ (HasDerivAt u (deriv u s) s ∧ ‖u s‖≤A ∧ ‖deriv u s‖≤A) ∧
    HasDerivAt v (deriv v s) s ∧ ‖v s‖≤K ∧ ‖deriv v s‖≤K}
  have hD : D∈𝓝 t := by
    filter_upwards [hI.mem_nhds ht,hU,hV] with s hs hu hv; exact ⟨hs,hu,hv⟩
  let r := fun i : D=>(⟨i.val,i.property.1⟩ : I)
  let T := fun s x=>test L u v (s,C s x)
  let G := fun s=>pre (p s) (q s) (slice L s) (B s) (V s) (u s) (deriv u s) (v s) (deriv v s)
  have H := product (hF.re r) (fun i=>u i.val) (fun i=>deriv u i.val) (fun i=>v i.val) (fun i=>deriv v i.val)
    (Family.param hA (fun i=>i.property.2.1.2.1)) (Family.param hA (fun i=>i.property.2.1.2.2))
    (Family.param hK (fun i=>i.property.2.2.2.1)) (Family.param hK (fun i=>i.property.2.2.2.2))
  have hmap (s : ℝ) (hs : s∈I) : AEMeasurable (C s) μ := (hcon s hs).measurable.aemeasurable
  have hG : Integrable (fun x=>G t (C t x)) μ := (integrable_map_measure hInt.aestronglyMeasurable (hmap t ht)).mp hInt
  have h := VisitFixedMomentDCT.pair μ hm t D hD T (fun s x=>G s (C s x))
    (fun s hs=>(hc s hs.1).comp (hcon s hs.1)) hG.aestronglyMeasurable
    (H.1.pull (reindex hC r)) (H.2.pull (reindex hC r)) (fun s hs=>hDer s hs.1 hs.2.1.1 hs.2.2.1)
  have he : (fun s=> ∫ x,test L u v (s,x) ∂μ.map (C s)) =ᶠ[𝓝 t] (fun s=>∫x,T s x ∂μ) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact integral_map (hmap s hs) (hc s hs).aestronglyMeasurable
  exact (h.congr_of_eventuallyEq he).congr_deriv (integral_map (hmap t ht) hInt.aestronglyMeasurable).symm
end
end ColdStartV13.VisitUniformPathExpectation
#print axioms ColdStartV13.VisitUniformPathExpectation.expect
