import ColdStartV13.SourceSeedFisher
import ColdStartV13.ShiftedSlopeRegression


/-! Fully source-oriented shifted-position entropy bound with the
joint position Fisher and actual momentum defect. -/
namespace ColdStartV13.SourceSeedShiftedCurrent
open MeasureTheory ProbabilityTheory InformationTheory Filter Set InnerProductSpace
open ColdStartV13.SourceSeedFisher
open ColdStartV13.ShiftedSlopeRegression ColdStartV13.ActualMeanSlope ColdStartV13.PastShiftedPlane
open ColdStartV13.RandomLengthDisintegration ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatPosteriorUpper
open ColdStartV13.GibbsCurvature ColdStartV13.ScoreAlgebra
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {p d : ℕ} {q L : ℝ}

theorem seed_shifted_current_jointFisher (F : Frame p q L (Space d)) (depth : ℕ)
    {ξ : ℝ} (hξ : 0 < ξ) (history : ℕ→ℝ×ℝ)
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    {m : ℝ} {C : NNReal} (hm : 0 < m) (hSC : StrongConvexOn univ m V)
    (hLip : LipschitzWith C (fderiv ℝ V)) {v : ℝ} (hv : 0 < v)
    (hwindow : 2*ξ*v ≤ 1) {dB : Space d→Space d}
    (hdB : MemLp dB 2 (heatLaw
      (pastPosition F depth ξ 0 (pastLengths 0 history)) v)) :
    let μ := pastPosition F depth ξ 0 (pastLengths 0 history)
    let Λ := phaseLaw F depth ξ history 0
    let ρ := slopeJoint F depth ξ history 0
    let G := meanSlope F depth ξ history 0
    ∃ R : Space d×Space d→ℝ, llr Λ ((gibbs V).prod (stdGaussian (Space d))) =ᵐ[Λ] R ∧
      Integrable (fun z : Space d×Space d => ‖gradient (fun y => R (y,z.2)) z.1‖^2) Λ ∧
      (klDiv μ (gibbs V)).toReal -
          (∫ x, forceGap V x (gradient V x) (G x) ξ ∂μ) -
          v*(∫ z : Space d×Space d, ‖gradient (fun y => R (y,z.2)) z.1‖^2 ∂Λ) ≤
        (∫ y, Real.log (density μ v y/density (gibbs V) v (y-dB y)) ∂(heatLaw μ v)) +
          ∫ z : (Space d×Space d)×Space d,
            inner ℝ z.1.2 (dB (z.1.1+Real.sqrt v • z.2)) ∂(ρ.prod (stdGaussian (Space d))) := by
  intro μ Λ ρ G
  obtain ⟨U,hU,hIU,hEq,hTail,_,_,hPlane⟩ :=
    actual_shifted_current_defect F depth hξ 0 history hV hIV hm hSC hLip hv hwindow hdB
  let γ := stdGaussian (Space d)
  have hΛ : Λ = γ.prod γ := rfl
  have hμ : μ = γ := by
    unfold μ pastPosition
    rw [pastKernel_eq_frozenPhase F depth ξ 0 history]
    change Λ.map Prod.fst = _
    rw [hΛ,Measure.map_fst_prod,measure_univ,one_smul]
  have hJ : Λ = μ.prod γ := by rw [hΛ,hμ]
  obtain ⟨hR,hI,hF⟩ := product_gibbs_positionFisher hU hV hIU hIV hTail hLip γ
  have hEq' : gibbs U = μ := hEq
  rw [hEq',← hJ] at hR hI hF
  refine ⟨gibbsLogRatio U V ∘ Prod.fst,hR,hI,?_⟩
  rw [← hF]
  exact hPlane

end
end ColdStartV13.SourceSeedShiftedCurrent
