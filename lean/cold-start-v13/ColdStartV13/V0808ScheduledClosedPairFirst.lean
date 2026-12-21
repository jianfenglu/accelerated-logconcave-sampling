import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808OriginalRawFirst
import ColdStartV13.V0808ClosedPairFirstDCT

/-! Original finite-precision C* on the true closed half-clock,
with the scheduled prior, padded attenuated raw law, fixed raw
likelihood, and actual normalized physical spare. -/
namespace ColdStartV13.V0808ScheduledClosedPairFirst
open Set MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap
open scoped BigOperators
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity (rawLaw State)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSparePhysical (precisionGain observedColumn)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitJetPolyPrice (Grows)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.GibbsCurvature
open ColdStartV13.V0808ClosedNativeChart (slice)
open ColdStartV13.V0808ClosedNativeProduct (output)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows C.p H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (hkLaw : (momentumObservedLaw (phaseLaw C.frame depth ξ history (jstep+1))
      (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)=
        densityLaw (stdGaussian (Joint X)) k) :
    let n := (paddedRows C.p H nw g₁ g₂).length
    let M := State d (n+1)
    let η := reduced (paddedCoeff C.p H nw g₁ g₂) ζ
    let P := gibbs (scaledPotential C.U C.a)
    let β := precisionGain p
    let b := observedColumn (spareCompletion η) (Fin.last n) β
    let α := (Real.sqrt (β^2-∑i,(η i)^2))⁻¹
    let μ := rawLaw C.frame depth ξ history jstep H nw time g₁ g₂ paths ζ p
    ∀e : ℝ→M≃M,
      (∀t∈I,(∀y,e t y=slice C t y) ∧ ContDiff ℝ 3 (e t) ∧ ContDiff ℝ 3 (e t).symm) →
      ContinuousOn (fun t=>∫y,output P (raw k b) α t (e t) y ∂μ.map (slice C t)) I ∧
        ∀t∈I,Integrable (output P (raw k b) α t (e t)) (μ.map (slice C t)) := by
  intro n M η P β b α μ e he
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
      C.hsc C.hU.continuous C.x₀ C.hmode))
  obtain ⟨_,hM,_,D,hD,hR⟩ := V0808OriginalRawFirst.actual C.frame depth hξ history jstep H nw time C.p1
    g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp k hk hkP hkLaw
  obtain ⟨hC,hP⟩ := raw_jets k hk hkP b
  have hG : Grows (fderiv ℝ (Real.log ∘ raw k b)) := by
    refine ⟨D,hD.le,1,fun y=>?_⟩
    simpa only [pow_one,Real.norm_of_nonneg (norm_nonneg _)] using hR y
  exact V0808ClosedPairFirstDCT.actual C P (raw k b) hC hP hG α μ hM e he

end
end ColdStartV13.V0808ScheduledClosedPairFirst

#assert_standard_axioms ColdStartV13.V0808ScheduledClosedPairFirst.actual
#print axioms ColdStartV13.V0808ScheduledClosedPairFirst.actual
