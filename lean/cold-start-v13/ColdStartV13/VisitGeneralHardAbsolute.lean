import ColdStartV13.VisitHardActualAbsolute
import ColdStartV13.VisitGeneralHardRawPair
import ColdStartV13.VisitHardAbsoluteRead
namespace ColdStartV13.VisitGeneralHardAbsolute
open MeasureTheory ProbabilityTheory Set Real ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ExponentialSquareMoment ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitHardSignedPosition (slot)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitHardClosedIdentity (hard)
open ColdStartV13.VisitPositionMixedScore (momScore)
open scoped RealInnerProductSpace MeasureTheory ENNReal
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => (X×X)


open ColdStartV13.VisitHardActualAbsolute (jetHard jet_growth jet_eq jet_measurable)
open ColdStartV13.VisitPrecisionSignSelection
local notation "Γ" => stdGaussian X
set_option maxHeartbeats 500000
omit [DecidableEq I] in
theorem absolute_read_of_selected (μ : Measure S) [IsProbabilityMeasure μ] (hMom : HasMoment μ)
    {a : ℝ} (t : ℝ→ℝ) (htM : Measurable t) (htP : ∀p∈Icc a (a+1), 0≤t p)
    (T : ℝ→S→ℝ) (hT : Measurable (Function.uncurry T)) (n : ℕ) {C : ℝ} (hC : 0≤C)
    (hG : ∀p∈Icc a (a+1), ∀z, ‖T p z‖≤C*(1+‖z‖)^n) (B : ℝ) :
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let E := fun p => ∫ z, T p z ∂(retainedLower μ (t p))
    (∀χ : ℝ→ℝ, Measurable χ → (∀p,0≤χ p ∧ χ p≤1) → |∫p,E p ∂bumpLaw a χ|≤B) →
    Integrable E ζ ∧ (∫p, |E p| ∂ζ) ≤ 2*B := by
  intro ζ E h
  let F := fun s : ℝ×(S×X) => T s.1 (retainedRead (t s.1) s.2)
  have hF : Measurable F := by
    apply hT.comp (f:=fun s : ℝ×(S×X) => (s.1,retainedRead (t s.1) s.2))
    unfold retainedRead OUGradientBudget.observedPair OUIntegratedMark.clock
    fun_prop
  have eq (p : ℝ) : E p = ∫ z : S×X, F (p,z) ∂μ.prod Γ := by
    exact integral_map (retainedRead_fixed_measurable _).aemeasurable
      ((hT.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  have hE : Measurable E := by
    rw [show E = _ from funext eq]
    exact hF.stronglyMeasurable.integral_prod_right'.measurable
  have hOne : bumpLaw a (fun _ => 1)=ζ := by simp [bumpLaw,ζ]
  have h2 := VisitGeneralHardRawPair.raw_L2 μ hMom t htP (fun _ => 1) (fun _ => le_rfl) T n hC hG hF.aestronglyMeasurable
  change MemLp F 2 ((bumpLaw a (fun _ => 1)).prod (μ.prod Γ)) at h2
  rw [hOne] at h2
  have : IsFiniteMeasure ζ := by
    rw [←hOne]
    exact (bumpLaw_subprobability a (fun _ => 1) (fun _ => le_rfl)).1
  have hi : Integrable E ζ := by
    rw [show E = _ from funext eq]
    exact (h2.integrable (by norm_num)).integral_prod_left
  have hh (s : Bool) := h (signPick s E) (signPick_measurable hE s) (signPick_nonnegative s E)
  have hx (s : Bool) : |∫ p, signPick s E p*E p ∂ζ|≤B := by
    simpa only [bumpLaw_integral a (signPick s E) E (signPick_measurable hE s)
      (fun p => (signPick_nonnegative s E p).1)] using hh s
  refine ⟨hi,?_⟩
  simpa only [two_mul] using signed_window_bounds_abs ζ E hE hi
    ((le_abs_self _).trans (hx true)) ((neg_le_abs _).trans (hx false))
omit [DecidableEq I] in
theorem absolute_actual_hard (μ : Measure S) [IsProbabilityMeasure μ] (hMom : HasMoment μ)
    {a : ℝ} (t : ℝ→ℝ) (htM : Measurable t) (htP : ∀p∈Icc a (a+1), 0≤t p)
    (G : ℝ→S→ℝ) (N : X→Y→L[ℝ]X) (hN : Continuous N) (hn : ∀x,‖N x‖≤1) (f : ℝ→S→Y)
    (n m : ℕ) {C D : ℝ} (hC : 0≤C) (hD : 0≤D) (B : ℝ) :
    let w := fun p => momScore (G p)
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let E := fun p => ∫ z, hard G N f p z ∂retainedLower μ (t p)
    (∀p∈Icc a (a+1), Differentiable ℝ (w p)) →
    Measurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (f q.1) q.2) →
    (∀p∈Icc a (a+1), ∀z, ‖fderiv ℝ (w p) z‖≤C*(1+‖z‖)^n) →
    (∀p∈Icc a (a+1), ∀z, ‖fderiv ℝ (f p) z‖≤D*(1+‖z‖)^m) →
    (∀χ : ℝ→ℝ, Measurable χ → (∀p,0≤χ p ∧ χ p≤1) → |∫p,E p ∂bumpLaw a χ|≤B) →
    Integrable E ζ ∧ (∫p, |E p| ∂ζ) ≤ 2*B := by
  intro w ζ E hw hwm hfm hW hF hsel
  let T := jetHard N w f
  let F := fun p => ∫z,T p z ∂retainedLower μ (t p)
  have he (p : ℝ) (hp : p∈Icc a (a+1)) : F p=E p := integral_congr_ae (ae_of_all _ (fun z => jet_eq G N f p z (hw p hp z)))
  have hS (χ : ℝ→ℝ) (hm : Measurable χ) (hn' : ∀p,0≤χ p ∧ χ p≤1) :
      |∫p,F p ∂bumpLaw a χ|≤B := by
    rw [integral_congr_ae ((bumpLaw_supported a χ).mono he)]
    exact hsel χ hm hn'
  obtain ⟨hI,hA⟩ := absolute_read_of_selected μ hMom t htM htP T
    (jet_measurable N hN w f hwm hfm) (m+n) (by positivity : 0≤(Fintype.card I : ℝ)*(D*C))
    (jet_growth N hn w f a n m hD hC hW hF) B hS
  have hae : F =ᵐ[ζ] E := (ae_restrict_mem measurableSet_Icc).mono he
  exact ⟨hI.congr hae,(integral_congr_ae (hae.mono fun _ hz => congrArg abs hz)).symm.le.trans hA⟩
end
end ColdStartV13.VisitGeneralHardAbsolute
#print axioms ColdStartV13.VisitGeneralHardAbsolute.absolute_actual_hard
