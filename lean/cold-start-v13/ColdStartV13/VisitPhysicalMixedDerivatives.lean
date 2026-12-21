import ColdStartV13.VisitActualPhysicalClockPrice
import ColdStartV13.VisitPhysicalSelectedOperator
import ColdStartV13.VisitInterpolatedSelectedOperator

/-! Appendix B: the physical projected score's mixed derivative, and differentiating the actual conditional operators on the selected window. -/
namespace ColdStartV13.VisitPhysicalMixedDerivatives
open MeasureTheory ProbabilityTheory Filter Set Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitPositionBesselMark (posDeriv marks)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitRetainedPositionScore
open ColdStartV13.VisitRetainedLikelihoodBridge
open ColdStartV13.VisitActualGaussianScoreEnvelope (stdDensity)
open ColdStartV13.VisitActualUpperDensityInputs (actual_upper_density_inputs local_polynomial)
open ColdStartV13.VisitClockPositionInput (relative_joint_likelihood_tilt)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open ColdStartV13.OUIntegratedMark (ouMark)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitClockPositionEnvelope
open ColdStartV13.VisitDerivativeBump (bumpLaw bumpLaw_supported)
open ColdStartV13.VisitDerivativeWindowBudget (windowDerivative)
open ColdStartV13.VisitPhysicalSelectedOperator
open ColdStartV13.VisitInterpolatedSelectedOperator
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.VisitScaledPrecisionGain (scaledGain)
open ColdStartV13.VisitPhysicalMomentumLower (physicalClockOperator)
open ColdStartV13.VisitInterpolatedMomentumLower (interpolatedClockOperator)
open scoped ContDiff Gradient RealInnerProductSpace ENNReal Topology
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X
local notation "Op" => (X →L[ℝ] X)

/-- The x score is literally the posterior of the upper x-score. Its o derivative is
the transpose of the x derivative of the true lower momentum score. The local
majorant used to differentiate the posterior is obtained from the physical joint
Gaussian density bound and upper score polynomial, not assumed. -/
theorem actual_projected_mixed_score (κ : Kernel X X) [IsMarkovKernel κ] (A : X→ℝ)
    {t β : ℝ} (ht : 0<t) (hβ₀ : 0<β) (hβ : β^2<1)
    (R : X→ℝ) (hR : Continuous R) (hRpos : ∀ x,0<R x)
    (q : S → ℝ≥0∞) {b C : ℝ} (hb : 0<b) (hC : 0≤C)
    (hGauss : ∀ᵐ y ∂(volume : Measure X).prod volume, q y ≤ ENNReal.ofReal (C*exp (-b*‖y‖^2)))
    (n : ℕ) {D : ℝ} (hD : 0≤D) :
    let U := relativeJointLog κ A β
    let G := Function.uncurry (relativeJointLog κ A (exp (-t)*β))
    let F := fun x => ouMark (retainedLaw (κ x) β) (upperPositionScore U x) t
    (∀ z : S, q z=ENNReal.ofReal (R z.1*(stdDensity z.2*exp (U z.1 z.2)))) →
    ContDiff ℝ 2 (Function.uncurry U) →
    (∀ z, ‖fderiv ℝ (Function.uncurry U) z‖≤D*(1+‖z‖)^n) →
    ContDiff ℝ 2 G →
    (∀ x o, posScore G (x,o) = F x o) ∧
    (∀ x o, DifferentiableAt ℝ (F x) o) ∧
    (∀ x o i j, inner ℝ (posDeriv (momScore G) (x,o) i) (std j) =
      inner ℝ (fderiv ℝ (F x) o (std j)) (std i)) := by
  intro U G F hDen hU hScore hG
  obtain ⟨_,hEnv⟩ := actual_upper_density_inputs U hU R hR hRpos q hDen hb hC hGauss n hD hScore
  have hUD (o : X) : Differentiable ℝ (fun x => U x o) :=
    (hU.differentiable (by decide)).comp (differentiable_id.prodMk (differentiable_const o))
  have hproj (x o : X) : posScore G (x,o) = F x o := by
    rw [posScore_eq_gradient _ _ (hG.differentiable (by decide) (x,o))]
    have hEq : (fun x' : X => G (x',o)) = fun x' => lowerLog Γ U t o x' - gaussianObservationOffset t o :=
      funext fun x' => (tied_likelihood_lower_log κ A ht hβ₀ hβ x' o).symm
    change gradient (fun x' => G (x',o)) x = _
    rw [hEq]
    have hGrad : gradient (fun x' => lowerLog Γ U t o x' - gaussianObservationOffset t o) x =
        gradient (lowerLog Γ U t o) x := by unfold gradient; rw [fderiv_sub_const]
    rw [hGrad]
    change _ = ouMark (retainedLaw (κ x) β) (upperPositionScore U x) t o
    rw [(relative_joint_likelihood_tilt κ A hβ x).2]
    exact position_score_mark_exact Γ U ht o x (.of_forall hUD) (relative_joint_likelihood_tilt κ A hβ x).1 (hEnv t ht x o)
  have hf (x : X) : (fun o => posScore G (x,o)) = F x := funext (hproj x)
  refine ⟨hproj,?_,?_⟩
  · intro x o
    rw [←hf x]
    exact ((posScore_smooth G hG).differentiable_one.comp
      ((differentiable_const x).prodMk differentiable_id)) o
  · intro x o i j
    rw [←hf x]
    exact mixed_score_transpose G hG (x,o) i j

variable [DecidableEq I]
set_option maxSynthPendingDepth 24
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 500000

/-- Integrability and the true Fréchet derivative of the selected T follow from the Gaussian
clock, plus precisely the polynomial bounds on the w derivatives used in the text. -/
theorem actual_clock_mixed_differentiation (w : ℝ→S→X)
    {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (χ : ℝ→ℝ) (hχ : Measurable χ) (hχB : ∀ p,0≤χ p ∧ χ p≤1)
    (hW : ∀ p∈Icc a (a+1), ContDiff ℝ 2 (w p))
    (hD1 : Measurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2))
    (hD2 : Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w q.1)) q.2))
    (n : ℕ) {D : ℝ} (hD : 0≤D)
    (hPoly : ∀ p∈Icc a (a+1), ∀ z : S, ‖fderiv ℝ (w p) z‖≤D*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) z‖≤D*(1+‖z‖)^n) (x o : X) :
    let μ := (bumpLaw a χ).prod Γ
    let B := fun y => retainedBlock w c v o y
    let Dp : ℝ×X → (X →L[ℝ] Op) := fun q => fderiv ℝ (fun y => B y q) x
    let T := selectedBlock w c a v χ o
    Integrable (B x) μ ∧ Integrable Dp μ ∧ HasFDerivAt T (∫ q, Dp q ∂μ) x ∧
    ∀ j i k : I, (∫ p in Icc a (a+1), χ p * windowDerivative (marks (fun _ => (0:Op)) w)
      c v p (Sum.inr (j,i),k) (x,o)) = inner ℝ (std i) (fderiv ℝ T x (std j) (std k)) := by
  intro μ B Dp T
  have he : positionEnvelope μ B x := by
    apply clock_position_envelope_of_polynomial w hc hc' ha hv χ (fun p => (hχB p).2)
      hW hD1 hD2 x o (s:=Metric.ball x 1) (Metric.ball_mem_nhds _ zero_lt_one)
      (C:=D*(2+‖x‖)^n) (by positivity) n
    intro y hy p hp z
    obtain ⟨h1,h2⟩ := hPoly p hp (y,z)
    exact ⟨h1.trans (local_polynomial D hD n x y z hy),h2.trans (local_polynomial D hD n x y z hy)⟩
  have hw := (bumpLaw_supported a χ).mono fun p hp => hW p hp
  obtain ⟨hB,hd,hT⟩ := selectedBlock_hasFDerivAt w c a v χ x o hw he
  exact ⟨hB,hd,hT,selected_spatial_mark_eq (fun _ => (0:Op)) w c a v χ hχ hχB x o hw he⟩

/-- The clock's Gaussian derivatives need Borel representatives only on the genuine
precision interval. Clamp the precision outside the window; all retained integrals,
their x derivatives, and their tested spatial marks are unchanged. -/
theorem clock_mixed_on_window (w : ℝ→S→X)
    {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (χ : ℝ→ℝ) (hχ : Measurable χ) (hχB : ∀ p,0≤χ p ∧ χ p≤1)
    (hW : ∀ p∈Icc a (a+1), ContDiff ℝ 2 (w p))
    (hD1 : Measurable (fun q : (Icc a (a+1))×S => fderiv ℝ (w q.1.1) q.2))
    (hD2 : Measurable (fun q : (Icc a (a+1))×S => fderiv ℝ (fderiv ℝ (w q.1.1)) q.2))
    (n : ℕ) {D : ℝ} (hD : 0≤D)
    (hPoly : ∀ p∈Icc a (a+1), ∀ z : S, ‖fderiv ℝ (w p) z‖≤D*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) z‖≤D*(1+‖z‖)^n) (x o : X) :
    let μ := (bumpLaw a χ).prod Γ
    let B := fun y => retainedBlock w c v o y
    let Dp : ℝ×X → (X →L[ℝ] Op) := fun q => fderiv ℝ (fun y => B y q) x
    let T := selectedBlock w c a v χ o
    Integrable (B x) μ ∧ Integrable Dp μ ∧ HasFDerivAt T (∫ q, Dp q ∂μ) x ∧
    ∀ j i k : I, (∫ p in Icc a (a+1), χ p*windowDerivative (marks (fun _ => (0:Op)) w)
      c v p (Sum.inr (j,i),k) (x,o)) = inner ℝ (std i) (fderiv ℝ T x (std j) (std k)) := by
  intro μ B Dp T
  let clip := fun p : ℝ => max a (min p (a+1))
  have hmem (p : ℝ) : clip p ∈ Icc a (a+1) :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  let clipMap := fun p : ℝ => (⟨clip p,hmem p⟩ : Icc a (a+1))
  have hmclip : Measurable clip := measurable_const.max (measurable_id.min measurable_const)
  have hm : Measurable clipMap := hmclip.subtype_mk
  have heq (p : ℝ) (hp : p∈Icc a (a+1)) : clip p=p := by
    dsimp only [clip]
    rw [min_eq_left hp.2,max_eq_right hp.1]
  let w' := fun p => w (clip p)
  let B' := fun y => retainedBlock w' c v o y
  let Dp' := fun q : ℝ×X => fderiv ℝ (fun y => B' y q) x
  let T' := selectedBlock w' c a v χ o
  have hW' (p : ℝ) (_ : p∈Icc a (a+1)) := hW (clip p) (hmem p)
  have hpoly' (p : ℝ) (_ : p ∈ Icc a (a+1)) := hPoly (clip p) (hmem p)
  have hcomp : Measurable (fun q : ℝ×S => (clipMap q.1,q.2)) :=
    (hm.comp measurable_fst).prodMk measurable_snd
  obtain ⟨hB',hD',hT',hI'⟩ := actual_clock_mixed_differentiation w' hc hc' ha hv χ hχ hχB hW'
    (hD1.comp hcomp) (hD2.comp hcomp) n hD hpoly' x o
  have hsupp : ∀ᵐ q : ℝ×X ∂μ, q.1∈Icc a (a+1) :=
    (Measure.quasiMeasurePreserving_fst (μ:=bumpLaw a χ) (ν:=Γ)).ae (bumpLaw_supported a χ)
  have hBe (q : ℝ×X) (hq : q.1∈Icc a (a+1)) : (fun y => B' y q) = (fun y => B y q) := by
    funext y
    change momentumBlock (w (clip q.1)) _ = momentumBlock (w q.1) _
    rw [heq q.1 hq]
  have hBea (y : X) : B' y =ᵐ[μ] B y := hsupp.mono fun q hq => congrFun (hBe q hq) y
  have hDe : Dp' =ᵐ[μ] Dp := hsupp.mono fun q hq => congrArg (fun f : X → Op => fderiv ℝ f x) (hBe q hq)
  have hTe : T'=T := funext fun y => integral_congr_ae (hBea y)
  have hTder : HasFDerivAt T (∫ q, Dp q ∂μ) x := by
    rw [←hTe,←integral_congr_ae hDe]
    exact hT'
  refine ⟨hB'.congr (hBea x),hD'.congr hDe,hTder,?_⟩
  intro j i k
  rw [←hTe,←hI' j i k]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet (Icc a (a+1)))] with p hp
  unfold windowDerivative
  have hw : w' p = w p := congrArg w (heq p hp)
  unfold marks
  simp only [hw]

theorem physical_clock_mixed_identity (κ : Kernel X X) [IsMarkovKernel κ] (A : X→ℝ)
    {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (χ : ℝ→ℝ) (hχ : Measurable χ) (hχB : ∀ p,0≤χ p ∧ χ p≤1) (n : ℕ) {D : ℝ} (hD : 0≤D)
    (x o : X) :
    let G := fun p => Function.uncurry (relativeJointLog κ A (exp (-ouPrecisionClock c v p)*absoluteGain c v))
    let w := fun p => momScore (G p)
    (∀ p∈Icc a (a+1), ContDiff ℝ 2 (G p)) →
    (∀ p∈Icc a (a+1), ContDiff ℝ 2 (w p)) →
    Measurable (fun q : (Icc a (a+1))×S => fderiv ℝ (w q.1.1) q.2) →
    Measurable (fun q : (Icc a (a+1))×S => fderiv ℝ (fderiv ℝ (w q.1.1)) q.2) →
    (∀ p∈Icc a (a+1), ∀ z : S, ‖fderiv ℝ (w p) z‖≤D*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) z‖≤D*(1+‖z‖)^n) →
    let μ := (bumpLaw a χ).prod Γ
    let B := fun y => retainedBlock w c v o y
    let Dp : ℝ×X → (X →L[ℝ] Op) := fun q => fderiv ℝ (fun y => B y q) x
    let T := fun y : X => physicalClockOperator (κ y) χ c a (a+1) v o
    Integrable (B x) μ ∧ Integrable Dp μ ∧ HasFDerivAt T (∫ q, Dp q ∂μ) x ∧
    ∀ j i k : I, (∫ p in Icc a (a+1), χ p*windowDerivative (marks (fun _ => (0:Op)) w)
      c v p (Sum.inr (j,i),k) (x,o)) = inner ℝ (std i) (fderiv ℝ T x (std j) (std k)) := by
  intro G w hG hW hD1 hD2 hPoly μ B Dp T
  have he : selectedBlock w c a v χ o = T := funext fun y =>
    selected_block_eq_physical_operator κ A hc hc' ha (by linarith [hv.1]) χ hχ (fun p => (hχB p).1) hG y o
  rw [←he]
  exact clock_mixed_on_window w hc hc' ha hv χ hχ hχB hW hD1 hD2 n hD hPoly x o

theorem interpolated_clock_mixed_identity (κ : Kernel X X) [IsMarkovKernel κ] (A : X→ℝ)
    {k h a v : ℝ} (hk : 0≤k) (hk' : k≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (hWin : h*(v+2)≤3/2)
    (χ : ℝ→ℝ) (hχ : Measurable χ) (hχB : ∀ p,0≤χ p ∧ χ p≤1) (n : ℕ) {D : ℝ} (hD : 0≤D)
    (x o : X) :
    let K' := normalizedKernel κ k h
    let β := scaledGain k h v
    let G := fun p => Function.uncurry (relativeJointLog K' A (exp (-ouPrecisionClock 0 v p)*β))
    let w := fun p => momScore (G p)
    (∀ p∈Icc a (a+1), ContDiff ℝ 2 (G p)) →
    (∀ p∈Icc a (a+1), ContDiff ℝ 2 (w p)) →
    Measurable (fun q : (Icc a (a+1))×S => fderiv ℝ (w q.1.1) q.2) →
    Measurable (fun q : (Icc a (a+1))×S => fderiv ℝ (fderiv ℝ (w q.1.1)) q.2) →
    (∀ p∈Icc a (a+1), ∀ z : S, ‖fderiv ℝ (w p) z‖≤D*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) z‖≤D*(1+‖z‖)^n) →
    let μ := (bumpLaw a χ).prod Γ
    let B := fun y => retainedBlock w 0 v o y
    let Dp : ℝ×X → (X →L[ℝ] Op) := fun q => fderiv ℝ (fun y => B y q) x
    let T := fun y : X => interpolatedClockOperator (κ y) χ k h a (a+1) v o
    Integrable (B x) μ ∧ Integrable Dp μ ∧ HasFDerivAt T (∫ q, Dp q ∂μ) x ∧
    ∀ j i k : I, (∫ p in Icc a (a+1), χ p*windowDerivative (marks (fun _ => (0:Op)) w)
      0 v p (Sum.inr (j,i),k) (x,o)) = inner ℝ (std i) (fderiv ℝ T x (std j) (std k)) := by
  intro K' β G w hG hW hD1 hD2 hPoly μ B Dp T
  have he : selectedBlock w 0 a v χ o = T := funext fun y =>
    selected_block_eq_interpolated_operator κ A hk hk' hh hh' ha (by linarith [hv.1]) hWin χ hχ (fun p => (hχB p).1) y o hG
  rw [←he]
  exact clock_mixed_on_window w (by norm_num) (by norm_num) ha hv χ hχ hχB hW hD1 hD2 n hD hPoly x o

end
end ColdStartV13.VisitPhysicalMixedDerivatives
