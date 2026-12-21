import ColdStartV13.VisitInitialPairScoreRejoin

namespace ColdStartV13.VisitInitialActualPairScoreRejoin
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap WithLp
open ColdStartV13.VisitInitialPairScoreRejoin ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitActualMovingChartControls ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitInitialPositionCotangent
open ColdStartV13.VisitRawFullDensity ColdStartV13.VisitGaussianArrayLikelihood
open ColdStartV13.VisitMovingGainScore ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitFiniteSparePair ColdStartV13.VisitRelativePairAdjoint
open ColdStartV13.VisitDensityRatioCalculus
open ColdStartV13.VisitActualMixedGainTape (paddedRows_length)
open ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.GainActualForwardClock ColdStartV13.RelativeDeBruijn
open ColdStartV13.GaussianSobolev (basisDir)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped BigOperators RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 1400000
variable {d : ℕ}
local notation "X" => Space d

/-- Plug the very e and f from the checked time derivative into this
identity. Its output is the existing raw mark k, with unchanged raw
law, and the position score used by the exact tested expectation.
The f/e conditions are precisely outputs of the native time column. -/
theorem actual {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} {κ : ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge (s*A))) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows (s*A) H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hg := (scheduled_row_inputs hA hK hdy hCut).1
    let n := (paddedRows (s*A) H nw g₁ g₂).length
    let M := State d (n+1)
    let R := lift (d:=d) (basis (0 : Fin (n+1)))
    let a := paddedCoeff (s*A) H nw g₁ g₂
    let b := observedColumn (spareCompletion (reduced a ζ)) (Fin.last n) (precisionGain p)
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    let P := gibbs (scaledPotential U (Precision.a A K))
    ∀ (e : ℝ→M≃M) (f : M→ℝ), RatioTwo f → μ=densityLaw (vol d (n+1)) f →
      (∀ t∈Ioo (0:ℝ) (1/2),∀ y,e t y=chartT F hg R (t,y)) →
      ∃ k : Joint X→ℝ, ContDiff ℝ 2 k ∧ (∀ y,0<k y) ∧
        μ=densityLaw (vol d (n+1)) (raw k b) ∧
        ∀ t∈Ioo (0:ℝ) (1/2),∀y,
        let L := fun x=>Real.log (obs (e t) f x)-Real.log (rdens P R t x)
        (∀i : Fin d, (VisitFiniteSparePair.U L (e t y)) i=
          posScore (obs (e t) (raw k b)) (rdens P R t) (e t y) (basisDir i)) ∧
        Z L (coeff a ζ p) (e t y)=rawZ k p b y := by
  intro F hg n M R a b μ P e f hf hμ he
  obtain ⟨k,hk₀,hkP,_,hRaw,_,_⟩ := VisitInitialRawMarkDerivative.actual F depth hξ
    history jstep H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  have hμ' : μ=densityLaw (vol d (n+1)) (raw k b) :=
    hRaw.trans (fixed_ambient_density (fun y : M=>k (readL b y))
      (hk₀.comp (readL b).contDiff) (fun y=>hkP _)).1
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable
    (Precision.a_pos (A:=A) (K:=K) (by omega : 1≤K))
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hSC hU.continuous x₀ hmode))
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit (0:Fin (n+1)))
  have hn : 0<n := by
    change 0<(paddedRows (s*A) H nw g₁ g₂).length
    rw [paddedRows_length]
    omega
  have ha := actual_coefficient a ζ (paddedCoeff_mass (s*A) H nw hg g₁ g₂) hζ₀ hζ₁ hp
  have hc := VisitActualMovingChartControls.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode R hR
    (fun t=>e t.val) (fun t=>he t.val t.property)
  refine ⟨k,hk₀,hkP,hμ',?_⟩
  intro t ht y
  have hv : 0<1-t^2 := by nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)]
  obtain ⟨hr,hs,hShift⟩ := root_spare_geometry F hg hn t (e t) (he t ht)
  exact pair_on_raw P R t hv k hk₀ hkP (precisionGain_bounds hp).1 b (coeff a ζ p)
    ha f hf (hμ.symm.trans hμ') (e t) (hc.sm ⟨t,ht⟩) (hc.invsm ⟨t,ht⟩)
    hr hs hShift y

#print axioms actual
end
end ColdStartV13.VisitInitialActualPairScoreRejoin
