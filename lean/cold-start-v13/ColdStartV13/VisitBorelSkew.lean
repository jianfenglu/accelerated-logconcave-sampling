import ColdStartV13.GainJointSkewFlow
import ColdStartV13.VisitLiveGaussianStep

/-! Insertion of a genuine jointly Borel skew clock into the v13
one-node conditional comparison law. -/
namespace ColdStartV13.VisitBorelSkew

open ColdStartV13.GainJointSkewFlow ColdStartV13.GainTriangularC1 ColdStartV13.GainSkewScalar
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitShiftVariance
open ColdStartV13.VisitGaussianBlocks ColdStartV13.VisitLiveGaussianStep
open ColdStartV13.VisitStorageBridge ColdStartV13.VisitController ColdStartV13.VisitScales
open ColdStartV13.VisitShift ColdStartV13.VisitValidity ColdStartV13.GibbsCurvature
open ColdStartV13.ForceMixing
open Set MeasureTheory ProbabilityTheory

noncomputable section

variable {H : Type*} [MeasurableSpace H]

set_option maxHeartbeats 400000 in
/-- The actual C¹,¹ posterior skew is admissible in the adaptive raw-tape
law. All geometric conditions (positive radius, positive speed, scalar
endpoint inside the disk) follow from the same live controller row.
Only the child induction hypotheses and measurability remain. -/
theorem source_auxiliary_actual_skew (μ : Measure H) [SFinite μ] {a κ : ℝ}
    {A K s d n : ℕ} {cfg : Config (s*A) d} (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K) (hd : n+1<K/2)
    {U : Space d → ℝ} (hk : 1≤κ) (ha : 0<a) (hU : ContDiff ℝ 1 U)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀≤U x)
    (center : H → Space d) (hc : Measurable center)
    {S : Fin cfg.row.refs.length → Type*} [∀ i, MeasurableSpace (S i)]
    (ν : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (ν i)]
    (Cref : ∀ i, (H×Space d) → S i → Space d)
    (hrc : ∀ i, Measurable (Function.uncurry (Cref i)))
    (hRef : ∀ᵐ t ∂(μ.prod (stdGaussian (Space d))),
      ∀ i, Measure.map (Cref i t) (ν i)=stdGaussian (Space d))
    {O : VisitGrid.Clock (s*A) → Type*} [∀ i, MeasurableSpace (O i)]
    (νout : ∀ i, Measure (O i)) [∀ i, IsProbabilityMeasure (νout i)]
    (Cout : ∀ i, (H × (Space d × Space d)) → O i → Space d)
    (ho : ∀ i, Measurable (Function.uncurry (Cout i)))
    (hOut : ∀ᵐ t ∂(μ.prod ((stdGaussian (Space d)).prod (stdGaussian (Space d)))),
      ∀ i, Measure.map (Cout i t) (νout i) = stdGaussian (Space d)) :
    let g := stdGaussian (Space d)
    let F := scaledPotential U a
    let π := gibbs F
    let r := cfg.row.radius
    let δ := cfg.row.speed
    let ϖ := endpoint (R (Precision.q A K) (r*δ))
    ∃ φ : Space d→Space d≃Space d, ∃ Ψ : ℝ→Space d→(Space d×Space d)→(Space d×Space d),
      (∀ x z, Ψ 0 x z=z) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ x z, HasDerivAt (fun u => Ψ u x z)
        (δ • (jointM φ (x,(Ψ t x z).1) (Ψ t x z).2,
          meanForce π F r x-axisForce π F r x ϖ (φ x (Ψ t x z).1))) t) ∧
      Measurable (Function.uncurry (Ψ 1)) ∧
      let W := referenceProjection (Precision.q A K) (K/2-(n+2)) cfg ∘ packingWithFirst
      let raw := fun t : ((H×Space d)×(∀ i,S i))×Space d =>
        (t.1.1.1,(W (t.1.1.2,fun i=>Cref i t.1.1 (t.1.2 i)),t.2))
      Measure.map (fun t : (((H×Space d)×(∀ i,S i))×Space d)×(∀ i,O i) =>
        let e := raw t.1
        (e.1,sourceReturnProjection (s*A) d (K/2-(n+2))
          ((Ψ 1 (center e.1) e.2).2,fun i => Cout i e (t.2 i))))
        ((((μ.prod g).prod (Measure.pi ν)).prod g).prod (Measure.pi νout)) = μ.prod g := by
  intro g F π r δ ϖ
  let P := VisitCoefficients.fixed_parameters hA hK hdy hcut
  have hReady := live.ready P (by omega)
  obtain ⟨hq,hq1⟩ := P.q_range
  obtain ⟨hr,hr1,hδ,hScale,_⟩ := hReady.current.shape.bounds hq hq1
  have hδ' : 0<δ := by change 0<cfg.row.speed; linarith
  have hR := R_pos hq (r*δ)
  have hR1 := (one_step hq hq1 (mul_pos hr hδ') hScale).2.1
  obtain ⟨hϖ,hϖ1,_⟩ := local_clock_gain hR hR1
  obtain ⟨_,φ,_,_,Ψ,h0,hder,hC,hLaw⟩ :=
    v13_joint_scalar_skew_flow hk ha hr hr1 hU hsc hLip x₀ hmode hϖ hϖ1 δ hδ'
  have hOne : (1:ℝ)∈Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hBorel := (hC 1 hOne).continuous.measurable
  refine ⟨φ,Ψ,h0,hder,hBorel,?_⟩
  exact source_auxiliary_from_raw_groups μ live hA hK hdy hcut hd ν Cref hrc hRef νout
    (fun h z => Ψ 1 (center h) z) (hBorel.comp ((hc.comp measurable_fst).prodMk measurable_snd))
    (Filter.Eventually.of_forall (fun h => hLaw 1 hOne (center h))) Cout ho hOut

end
end ColdStartV13.VisitBorelSkew
