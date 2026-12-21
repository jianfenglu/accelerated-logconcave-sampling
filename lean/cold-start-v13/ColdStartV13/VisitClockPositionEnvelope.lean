import ColdStartV13.VisitPositionClockMarker
import ColdStartV13.VisitOUPositionPolynomial
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! The actual position differentiation envelope of Appendix B follows
from locally uniform polynomial bounds on the first two w jets. -/
namespace ColdStartV13.VisitClockPositionEnvelope
open MeasureTheory ProbabilityTheory Filter Set Real ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitDerivativeBump (bumpLaw bumpLaw_supported bumpLaw_subprobability)
open ColdStartV13.VisitOUPositionPolynomial (observedPair_norm_le)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitShiftedDerivativeBudget (shifted_ou_time_and_noise)
open ColdStartV13.OUGradientBudget (observedPair)
open ColdStartV13.OUIntegratedMark (clock)
open scoped ContDiff Topology ENNReal
noncomputable section

variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Op" => (X →L[ℝ] X)
local notation "Γ" => stdGaussian X

theorem retainedBlock_fderiv_operator (w : ℝ → S → X) (c v : ℝ) (o x : X) (q : ℝ×X)
    (hw : ContDiff ℝ 2 (w q.1)) :
    fderiv ℝ (fun y => retainedBlock w c v o y q) x =
      momentumSlot.comp ((fderiv ℝ (fderiv ℝ (w q.1)) (x,lowerMomentum c v q.1 o q.2)).comp
        (inl ℝ X X)) := by
  let o' := lowerMomentum c v q.1 o q.2
  let P := (fun y : X => (y,o'))
  have hP : HasFDerivAt P (inl ℝ X X) x := (hasFDerivAt_id x).prodMk (hasFDerivAt_const o' x)
  have hD := ((hw.fderiv_right (m:=1) (by norm_num)).differentiable_one (x,o')).hasFDerivAt
  exact ((momentumSlot (I:=I)).hasFDerivAt.comp x (hD.comp x hP)).fderiv

theorem momentumBlock_norm_le (w : S→X) (q : S) : ‖momentumBlock w q‖ ≤ ‖fderiv ℝ w q‖ := by
  apply (momentumBlock w q).opNorm_le_bound (norm_nonneg _)
  intro z
  change ‖fderiv ℝ w q (0,z)‖ ≤ _
  simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using
    (fderiv ℝ w q).le_opNorm (0,z)

theorem retainedBlock_fderiv_norm_le (w : ℝ → S → X) (c v : ℝ) (o x : X) (q : ℝ×X)
    (hw : ContDiff ℝ 2 (w q.1)) :
    ‖fderiv ℝ (fun y => retainedBlock w c v o y q) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ (w q.1)) (x,lowerMomentum c v q.1 o q.2)‖ := by
  let D := fderiv ℝ (fderiv ℝ (w q.1)) (x,lowerMomentum c v q.1 o q.2)
  change ‖fderiv ℝ (fun y => retainedBlock w c v o y q) x‖ ≤ ‖D‖
  apply (fderiv ℝ (fun y => retainedBlock w c v o y q) x).opNorm_le_bound (norm_nonneg D)
  intro u
  apply ((fderiv ℝ (fun y => retainedBlock w c v o y q) x) u).opNorm_le_bound (by positivity)
  intro z
  rw [retainedBlock_jet w c v o x q hw]
  change ‖D (u,0) (0,z)‖ ≤ _
  have hu : ‖D (u,0)‖ ≤ ‖D‖*‖u‖ := by
    simpa only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] using D.le_opNorm (u,0)
  calc
    _ ≤ ‖D (u,0)‖*‖z‖ := by
      simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using (D (u,0)).le_opNorm (0,z)
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)

set_option maxHeartbeats 450000 in
/-- No Bochner integrability or spatial differentiation premise on the
clock is needed beyond the given local polynomial first/second jets and
their usual Borel parameter representatives. -/
theorem clock_position_envelope_of_polynomial (w : ℝ → S → X)
    {c a v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (χ : ℝ→ℝ) (hχ : ∀ p,χ p≤1)
    (hW : ∀ p∈Icc a (a+1), ContDiff ℝ 2 (w p))
    (hD1 : Measurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2))
    (hD2 : Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w q.1)) q.2))
    (x o : X) {s : Set X} (hs : s∈𝓝 x) {C : ℝ} (hC : 0≤C) (n : ℕ)
    (hGrow : ∀ x'∈s, ∀ p∈Icc a (a+1), ∀ z : X,
      ‖fderiv ℝ (w p) (x',z)‖≤C*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) (x',z)‖≤C*(1+‖z‖)^n) :
    positionEnvelope ((bumpLaw a χ).prod Γ) (retainedBlock w c v o) x := by
  let ζ := bumpLaw a χ
  let μ := ζ.prod Γ
  have hζ : IsFiniteMeasure ζ := (bumpLaw_subprobability a χ hχ).1
  let B := fun q : ℝ×X => C*((1+‖o‖)+‖q.2‖)^n
  let Y := fun (y : X) (q : ℝ×X) => (q.1,(y,lowerMomentum c v q.1 o q.2))
  have hYM (y : X) : Measurable (Y y) := by
    unfold Y lowerMomentum observedPair clock ouPrecisionClock
      ColdStartV13.VisitSparePrecisionSpeed.spareLogGain
      ColdStartV13.VisitSparePrecisionSpeed.spareVariance
    fun_prop
  have hm (y : X) : Measurable (retainedBlock w c v o y) :=
    (momentumSlot (I:=I)).continuous.measurable.comp (hD1.comp (hYM y))
  let D2 := fun T : S →L[ℝ] (S →L[ℝ] X) =>
    (momentumSlot (I:=I)).comp (T.comp (inl ℝ X X))
  have hD2M : Continuous D2 := continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have hH : ∀ᵐ q : ℝ×X ∂μ, q.1∈Icc a (a+1) :=
    (measurePreserving_fst (μ:=ζ) (ν:=Γ)).quasiMeasurePreserving.ae (bumpLaw_supported a χ)
  have hDerM : AEStronglyMeasurable (fun q => fderiv ℝ (fun y => retainedBlock w c v o y q) x) μ := by
    apply ((hD2M.measurable.comp (hD2.comp (hYM x))).aestronglyMeasurable).congr
    filter_upwards [hH] with q hq
    exact (retainedBlock_fderiv_operator w c v o x q (hW q.1 hq)).symm
  have hLp : MemLp (id : X→X) n Γ := IsGaussian.memLp_id _ _ (by simp)
  have hL : Integrable (fun z : X => C*((1+‖o‖)+‖z‖)^n) Γ := by
    have hL := (memLp_const (μ:=Γ) (p:=(n:ℝ≥0∞)) (1+‖o‖)).add hLp.norm
    refine ((hL.integrable_norm_pow' (p:=n)).const_mul C).congr ?_
    exact ae_of_all _ fun z => by
      change C*‖(1+‖o‖)+‖z‖‖^n = _
      rw [Real.norm_of_nonneg (by positivity)]
  have hBI : Integrable B μ := hL.comp_snd ζ
  have hBoth : ∀ᵐ q : ℝ×X ∂μ, ∀ y∈s, ‖retainedBlock w c v o y q‖ ≤ B q ∧
      ‖fderiv ℝ (fun y' => retainedBlock w c v o y' q) y‖ ≤ B q := by
    filter_upwards [hH] with q hq y hy
    let z := lowerMomentum c v q.1 o q.2
    have hz : ‖z‖≤‖o‖+‖q.2‖ :=
      observedPair_norm_le (shifted_ou_time_and_noise hc₀ hc₁ ha hq hv).1.le o q.2
    have hb : C*(1+‖z‖)^n≤B q :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC
    obtain ⟨h₁,h₂⟩ := hGrow y hy q.1 hq z
    exact ⟨(momentumBlock_norm_le (w q.1) (y,z)).trans (h₁.trans hb),
      (retainedBlock_fderiv_norm_le w c v o y q (hW _ hq)).trans (h₂.trans hb)⟩
  exact ⟨s,B,hs,Eventually.of_forall (fun y => (hm y).aestronglyMeasurable),
    hBI.mono' (hm x).aestronglyMeasurable (hBoth.mono fun q hq => (hq x (mem_of_mem_nhds hs)).1),
    hDerM,hBI,hBoth.mono fun q hq y hy => (hq y hy).2⟩

end
end ColdStartV13.VisitClockPositionEnvelope
