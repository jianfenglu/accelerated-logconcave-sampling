import ColdStartV13.VisitTerminalOriginalTargetReference
import ColdStartV13.VisitTerminalScheduledSourceEntropy
import ColdStartV13.VisitTerminalActualSourceFisher

namespace ColdStartV13.VisitTerminalRoughCanonicalSource
open Set Real MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GaussianConvolution (smoothedPotential)
open ColdStartV13.GibbsCurvature
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalSourceRelativeDensity (dens)
open ColdStartV13.VisitTerminalSourcePositionFisher (intrinsic)
open ColdStartV13.VisitTerminalCombinedRoughCap (rms)
open scoped ContDiff NNReal Gradient ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- The same pre-tree refreshed comparison law supplies the fixed old
joint Haar version P, the actual target-position reference at width one,
and precisely the Fisher and conditional entropy used in the original
noisy-row cap. This is not the width sqrt(3/4) terminal reference. -/
theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step : ℕ) :
    let μ := gibbs (scaledPotential C.U C.a)
    let J₀ := smoothedPotential μ 1
    let ν := heatLaw μ 1
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    IsProbabilityMeasure ν ∧ ContDiff ℝ 2 J₀ ∧
    LipschitzWith (⟨C.a,C.pars.1.le⟩ : NNReal) (gradient J₀) ∧
    klDiv Λ (ν.prod (stdGaussian X)) ≠ ⊤ ∧
    0≤(klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal ∧
    ∃ P : Joint X→ℝ, Λ.map (WithLp.toLp 2)=densityLaw volume P ∧
      ContDiff ℝ 2 P ∧ (∀x,0<P x) ∧ 0≤rms Λ (intrinsic (dens P) J₀) := by
  intro μ J₀ ν Λ
  have hF : Integrable (fun x=>exp (-(scaledPotential C.U C.a) x)) volume :=
    scaled_integrable C.pars.1 (gibbs_integrable_of_mode
      (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hF
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw μ 1
  obtain ⟨hJ,_,_,_,_,hLip,_,_⟩ :=
    VisitTerminalOriginalTargetReference.actual C.hk C.pars.1 C.hsc C.hU C.hlip C.x₀ C.hmode
      (r:=1) zero_lt_one le_rfl
  obtain ⟨hKL,hK⟩ := VisitTerminalScheduledSourceEntropy.actual C.frame depth hξ hist step μ
  obtain ⟨P,_,hP,_,dP,_,pP,_,_,_⟩ := VisitTerminalActualSourceFisher.actual
    C.frame depth hξ hist step (β:=1) zero_le_one le_rfl J₀ hLip
  exact ⟨inferInstance,hJ.of_le (by norm_num),hLip,hKL,hK,P,hP,dP,pP,
    integral_nonneg (fun _=>sq_nonneg _)⟩
end
end ColdStartV13.VisitTerminalRoughCanonicalSource
#print axioms ColdStartV13.VisitTerminalRoughCanonicalSource.actual
