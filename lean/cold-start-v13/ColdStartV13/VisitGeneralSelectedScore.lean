import ColdStartV13.VisitGeneralGainTail
import ColdStartV13.VisitSelectedSourceScorePrice
import ColdStartV13.VisitInterpolatedSelectedOperator
namespace ColdStartV13.VisitGeneralSelectedScore
open MeasureTheory ProbabilityTheory Filter Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGeneralGainClock ColdStartV13.VisitGeneralGainMatrix ColdStartV13.VisitGeneralGainShape
open ColdStartV13.VisitGeneralGainTail ColdStartV13.VisitGainFamilyPotential ColdStartV13.VisitGainFamilyObservation
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitPositionMixedScore ColdStartV13.VisitMatrixCoordinates
open ColdStartV13.VisitSpectralTailDecay ColdStartV13.VisitSelectedSpectralTransport ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitHardGainSections ColdStartV13.VisitSelectedMomentumQ ColdStartV13.VisitInterpolatedSelectedOperator
open ColdStartV13.VisitGaussianFibreClock ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.VisitRetainedPositionScore (upperPositionScore)
open ColdStartV13.VisitMatrixPositionCutoff (scoreCost)
open ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open private cont_grad from ColdStartV13.VisitActualMatrixAdjoint
open scoped RealInnerProductSpace ContDiff Gradient ENNReal
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X
local notation "Op" => X →L[ℝ] X
def chosen (w : ℝ→S→X) (t : ℝ→ℝ) (a : ℝ) (χ : ℝ→ℝ) (o x : X) : Op :=
  ∫q : ℝ×X,momentumBlock (w q.1) (x,observedPair (t q.1) (o,q.2)) ∂(bumpLaw a χ).prod Γ
theorem chosen_norm_measurable (w : ℝ→S→X) (t : ℝ→ℝ) (a : ℝ) (χ : ℝ→ℝ)
    (ht : Measurable t) (hχ : ∀p, χ p≤1)
    (hD : StronglyMeasurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2)) :
    Measurable (fun z : S => ‖chosen w t a χ z.2 z.1‖) := by
  let T := fun q : S×(ℝ×X) => (q.2.1,(q.1.1,observedPair (t q.2.1) (q.1.2,q.2.2)))
  have hT : Measurable T := by unfold T observedPair clock; fun_prop
  let F := fun q : S×(ℝ×X) => momentumBlock (w q.2.1) (T q).2
  have hF : StronglyMeasurable F := momentumSlot.continuous.comp_stronglyMeasurable (hD.comp_measurable hT)
  let : IsFiniteMeasure (bumpLaw a χ) := (bumpLaw_subprobability a χ hχ).1
  exact (hF.integral_prod_right' (ν:=(bumpLaw a χ).prod Γ)).norm.measurable
variable [DecidableEq I]
theorem selected_is_operator (κ : Kernel X X) [IsMarkovKernel κ] (A : X→ℝ)
    {g dg : ℝ→ℝ} {a v σ η : ℝ} (C : Chart g dg a v σ η)
    (χ : ℝ→ℝ) (hχ : Measurable χ) (hχ0 : ∀p,0≤χ p)
    (x o : X) :
    let t := time g v
    let G := fun p => Function.uncurry (relativeJointLog κ A (exp (-t p)*g v))
    (∀p∈Icc a (a+1), ContDiff ℝ 2 (G p)) →
    chosen (fun p => momScore (G p)) t a χ o x=operator (κ x) χ g a v o := by
  intro t G hG
  let F := fun q : ℝ×X => fibreQ (κ x) g (noiseStd g) (q.1,observer g v (q.1,(o,q.2)))
  calc
    _ = ∫q,toOperator (F q) ∂(bumpLaw a χ).prod Γ := by
      apply integral_congr_ae
      have hm := (Measure.quasiMeasurePreserving_fst (μ:=bumpLaw a χ) (ν:=Γ)).ae (bumpLaw_supported a χ)
      filter_upwards [hm] with q hq
      have hn := (C.bounds (show q.1∈Icc a v from ⟨hq.1,hq.2.trans C.gap.le⟩)).1
      have hgain := (attenuation C.toWindow hq).2
      have hw := gainPotential_contDiff (κ x) hn
      dsimp only [F]
      rw [matrix_eq (κ x) hn]
      apply momentum_block_q_of_section (G q.1) (hG _ hq) _ _ _ hw (A x-log (HeatEquation.prefactor X 1))
      intro y
      change A x+ell (κ x) (exp (-time g v q.1)*g v) y=_
      rw [hgain,ell_eq_gain_relative _ hn.le]; ring
    _ = _ := bump_prod_operator_integral a χ hχ hχ0 F
omit [DecidableEq I] in
theorem source_price (ν : Measure X) [IsProbabilityMeasure ν]
    (K : Kernel X X) [IsMarkovKernel K] (U : X→X→ℝ) (hU : ContDiff ℝ 2 (Function.uncurry U))
    (J : X→ℝ) (hJ : ContDiff ℝ 1 J) (w : ℝ→S→X) (t : ℝ→ℝ) (a : ℝ) (χ : ℝ→ℝ)
    (ht : Measurable t) (hχ : ∀p,χ p≤1) (hD : StronglyMeasurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2))
    {b C L : ℝ} (hC : 0≤C) (hL : 0≤L) (hTail : ∀ᵐ x ∂ν,
      (∫⁻o in {o | b<‖chosen w t a χ o x‖},ENNReal.ofReal (‖chosen w t a χ o x‖^4) ∂K x)≤ENNReal.ofReal ((2:ℝ)^(-L*(C+8)))) :
    let μ := ν ⊗ₘ K
    let f := fun z : S => upperPositionScore U z.1 z.2
    let B := fun z : S => scoreCost (gradient (fun x => U x z.2)) (chosen w t a χ z.2) z.1
    MemLp f 2 μ → (∫⁻z, ENNReal.ofReal (‖f z-gradient J z.1‖^4) ∂μ)≤ENNReal.ofReal ((2:ℝ)^(L*C)) →
    Integrable B μ ∧ (∫z,B z ∂μ)≤(b^2+2)*(∫z,‖f z‖^2 ∂μ)+8*(2:ℝ)^(-4*L) := by
  intro μ f B h2 hm
  have he : f = posScore (Function.uncurry U) := funext fun z =>
    (posScore_eq_gradient _ _ (hU.differentiable (by decide) z)).symm
  have hf : Measurable f := he ▸ (posScore_smooth _ hU).continuous.measurable
  let F := fun z : S => ‖f z-gradient J z.1‖^4
  have hF : Measurable F := ((hf.sub ((cont_grad hJ).measurable.comp measurable_fst)).norm.pow_const 4)
  have h0 : 0 ≤ᵐ[μ] F := ae_of_all _ fun z => by unfold F; positivity
  have h4 : Integrable F μ := ⟨hF.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal h0).mpr (hm.trans_lt ENNReal.ofReal_lt_top)⟩
  have hM : (∫ z, F z ∂μ) ≤ (2:ℝ)^(L*C) := by
    apply (ENNReal.ofReal_le_ofReal_iff (show 0≤(2:ℝ)^(L*C) by positivity)).mp
    rw [ofReal_integral_eq_lintegral_ofReal h4 h0]
    exact hm
  exact joint_score_negligible ν K _ (chosen_norm_measurable w t a χ ht hχ hD)
    (fun _ => norm_nonneg _) f hf (gradient J) (h2.integrable_norm_pow (p:=2) (by norm_num)) h4
    hC hL hM hTail

theorem selected_hQ (ν : Measure X) [IsProbabilityMeasure ν] (κ Hi : Kernel X X)
    [IsMarkovKernel κ] [IsMarkovKernel Hi] (A J : X→ℝ) (hJ : ContDiff ℝ 1 J)
    {g dg : ℝ→ℝ} {a v σ η C₀ L R : ℝ} (C : Chart g dg a v σ η)
    (χ : ℝ→ℝ) (hχ : Measurable χ) (hB : ∀p,0≤χ p ∧ χ p≤1)
    (hC : 0≤C₀) (hL : 1≤L) (hd : 0<VisitMatrixEntropyEndpoints.dimension I)
    (hR : 10≤R) (hlogR : log R≤L) (hdl : log (VisitMatrixEntropyEndpoints.dimension I)≤L)
    (hN : v/η≤2*R) (hS : v^2/(2*σ)≤4*R^2) (hHi : ∀x,Hi x=retainedLaw (κ x) (g v)) :
    let t := time g v
    let U := relativeJointLog κ A (g v)
    let G := fun p => Function.uncurry (relativeJointLog κ A (exp (-t p)*g v))
    let w := fun p => momScore (G p)
    let μ := ν ⊗ₘ Hi
    let f := fun z : S => upperPositionScore U z.1 z.2
    let B := fun z : S => scoreCost (gradient (fun x => U x z.2)) (chosen w t a χ z.2) z.1
    ContDiff ℝ 2 (Function.uncurry U) → (∀p∈Icc a (a+1),ContDiff ℝ 2 (G p)) →
    StronglyMeasurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2) → MemLp f 2 μ →
    (∫⁻z,ENNReal.ofReal (‖f z-gradient J z.1‖^4) ∂μ)≤ ENNReal.ofReal ((2:ℝ)^(L*C₀)) →
    Integrable B μ ∧ (∫z,B z ∂μ)≤ ((threshold (C₀+8) L R)^2+2)*(∫z,‖f z‖^2 ∂μ)+8*(2:ℝ)^(-4*L) := by
  intro t U G w μ f B hU hG hD h2 hM
  let : MeasurableSpace Op := borel Op
  let : BorelSpace Op := ⟨rfl⟩
  apply source_price ν Hi U hU J hJ w t a χ (measurable_const.sub (Real.measurable_log.comp C.measurable))
    (fun p => (hB p).2) hD hC (by linarith) _ h2 hM
  apply ae_of_all; intro x
  have he : ∀o,chosen w t a χ o x=operator (κ x) χ g a v o :=
    fun o => selected_is_operator κ A C χ hχ (fun p => (hB p).1) x o hG
  simp_rw [he]
  rw [hHi x]
  exact negligible (κ x) C hχ hB hd hL (by linarith : 0≤C₀+8) hR hlogR hdl hN hS
end
end ColdStartV13.VisitGeneralSelectedScore
#print axioms ColdStartV13.VisitGeneralSelectedScore.selected_hQ
