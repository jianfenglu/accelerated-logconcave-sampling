import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808ZeroClockMean
import ColdStartV13.GainFieldLipschitz
import ColdStartV13.V0808RetainedFisherRealization

/-! The original old position factor, on the exact observed phase used
by the closed-clock zero pairing. The heat reference and its Lipschitz
constant are constructed from the selected manuscript data. -/
namespace ColdStartV13.V0808OldPositionFisher
open MeasureTheory ProbabilityTheory WithLp
open scoped NNReal ENNReal Gradient
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential)
open ColdStartV13.GaussianConvolution (smoothedPotential smoothedPotential_contDiff)
open ColdStartV13.FisherHeatPointwise (logDensity)
open ColdStartV13.HeatEquation (density prefactor normalizer weight)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw length length_pos)
open ColdStartV13.SourceScheduledFisher (scheduledPreNoise)
open ColdStartV13.ComparisonMomentStep (noisyPhase)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.KineticCanonicalFisherHistory (canonicalFisher)
open ColdStartV13.RandomLengthDisintegration (pastLengths)
open ColdStartV13.V0808ZeroClockPosition (compact)
open ColdStartV13.V0808SharpPositionDensity (position)
open ColdStartV13.VisitGaussianArrayLikelihood (gaussian_pair_to_L2)
open ColdStartV13.VisitJointPhaseDensityPullback (map_density_pullback)
open ColdStartV13.VisitRawFullDensity (fixed_ambient_density)
open private gradient_lipschitz_of_bounds from ColdStartV13.GainFieldLipschitz
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def prior (C : Data d) : Measure X := gibbs (scaledPotential C.U C.a)
def potential (C : Data d) (x : X) : ℝ := -logDensity (prior C) 1 x

theorem reference (C : Data d) :
    IsProbabilityMeasure (prior C) ∧
      LipschitzWith (⟨C.a,C.pars.1.le⟩ : NNReal) (gradient (potential C)) := by
  have h := SmoothGibbsCurvature.v13_normalized_posterior_curvature C.hk C.pars.1
    (by norm_num : (0:ℝ)<1) le_rfl C.hsc (C.hU.differentiable one_ne_zero)
    C.hlip C.x₀ C.hmode
  let : IsProbabilityMeasure (prior C) := h.1
  refine ⟨h.1,?_⟩
  have he : smoothedPotential (prior C) 1=potential C := by
    funext y
    unfold smoothedPotential potential logDensity density prefactor normalizer weight
    simp only [one_pow, mul_one, norm_sub_rev y]
  have h0 : 0≤C.a/(C.κ+C.a) :=
    div_nonneg C.pars.1.le (add_nonneg (zero_lt_one.trans_le C.hk).le C.pars.1.le)
  rw [←he]
  exact gradient_lipschitz_of_bounds (smoothedPotential_contDiff (prior C) zero_lt_one)
    h0 C.pars.1.le h.2.1

theorem compact_law (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
    (ν : Measure (X×X)) (hν : ν.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    ν=densityLaw ((volume : Measure X).prod (volume : Measure X)) (compact k) := by
  let G := (stdGaussian X).prod (stdGaussian X)
  let T : X×X→Joint X := WithLp.toLp 2
  let U : Joint X→X×X := WithLp.ofLp
  have hT : Measurable T := WithLp.measurable_toLp 2 _
  have hU : Measurable U := WithLp.measurable_ofLp 2 _
  have hGT : (densityLaw G (k ∘ T)).map T=densityLaw (stdGaussian (Joint X)) k := by
    have h := map_density_pullback G hT hk.continuous.measurable.ennreal_ofReal
    have hG : G.map T=stdGaussian (Joint X) := gaussian_pair_to_L2
    rw [hG] at h
    exact h
  have hGk : ν=densityLaw G (k ∘ T) := by
    change ν.map T=densityLaw (stdGaussian (Joint X)) k at hν
    have h := congrArg (fun m : Measure (Joint X)=>m.map U) (hν.trans hGT.symm)
    rw [Measure.map_map hU hT,Measure.map_map hU hT,
      show U ∘ T=id from rfl,Measure.map_id] at h
    simpa only [Measure.map_id] using h
  have hTc : ContDiff ℝ 2 T := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff
  exact hGk.trans (fixed_ambient_density (k ∘ T) (hk.comp hTc) (fun z=>hkP _)).1

theorem actual (C : Data d) (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ) (step : ℕ)
    {p : ℝ} (hp : 10≤p) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    let β := precisionGain p
    let ν := momentumObservedLaw Λ β (√(1-β^2))
    ν.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    MemLp (position (compact k) (potential C)) 2 ν ∧
      (∫ z,‖position (compact k) (potential C) z‖^2 ∂ν)≤
        canonicalFisher C.frame depth ξ (potential C) (step+1) (pastLengths (step+1) hist) := by
  intro Λ β ν hν
  let Q := scheduledPreNoise C.frame depth ξ hist step
  let b := length (hist step).1 (hist step).2
  let U := V0808RetainedFisherRealization.mark Q b ξ p (potential C)
  let u := position (compact k) (potential C)
  have hp0 : 0<p := lt_of_lt_of_le (by norm_num) hp
  have hb : 0<b := length_pos _ _
  have ⟨_,hc,hcP⟩ := fixed_ambient_density (fun y : X×X=>k (WithLp.toLp 2 y))
    (hk.comp (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff) (fun y=>hkP _)
  have hLaw := compact_law k hk hkP ν hν
  have hEq : u=ᵐ[ν] U := by
    have hν' : ν=momentumObservedLaw (noisyPhase Q b ξ) β (√(1-β^2)) := rfl
    rw [hν'] at hLaw ⊢
    exact V0808SharpPositionDensity.identifies Q hb ξ hp0 (potential C) (compact k)
      (hc.differentiable (by norm_num)) hcP hLaw
  have hU : MemLp U 2 ν ∧ (∫ z,‖U z‖^2 ∂ν)≤
      canonicalFisher C.frame depth ξ (potential C) (step+1) (pastLengths (step+1) hist) :=
    V0808RetainedFisherRealization.scheduled C.frame depth ξ hist step hp0 (potential C)
      (reference C).2
  refine ⟨(memLp_congr_ae hEq).2 hU.1,?_⟩
  exact (integral_congr_ae (hEq.mono (fun z hz=>congrArg (fun w : X=>‖w‖^2) hz))).trans_le hU.2

end
end ColdStartV13.V0808OldPositionFisher

#assert_standard_axioms ColdStartV13.V0808OldPositionFisher.reference
#print axioms ColdStartV13.V0808OldPositionFisher.reference
#assert_standard_axioms ColdStartV13.V0808OldPositionFisher.compact_law
#print axioms ColdStartV13.V0808OldPositionFisher.compact_law
#assert_standard_axioms ColdStartV13.V0808OldPositionFisher.actual
#print axioms ColdStartV13.V0808OldPositionFisher.actual
