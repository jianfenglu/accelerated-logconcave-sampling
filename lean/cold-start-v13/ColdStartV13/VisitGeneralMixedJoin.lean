import ColdStartV13.VisitActualMixedJoin
import ColdStartV13.VisitGeneralHardRawPair
namespace ColdStartV13.VisitGeneralMixedJoin
open MeasureTheory ProbabilityTheory Set Real Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitHardClosedIdentity (hard)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitActualEasyRead (easy)
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.ExponentialSquareMoment
open scoped MeasureTheory
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => (X×X)


open ColdStartV13.VisitDerivativeBump
local notation "Γ" => stdGaussian X
set_option maxHeartbeats 600000
omit [DecidableEq I] in
theorem observation_integrable (μ : Measure S) [IsProbabilityMeasure μ] (hMom : HasMoment μ)
    {a : ℝ} (t : ℝ→ℝ) (htM : Measurable t) (htP : ∀p∈Icc a (a+1), 0≤t p)
    (T : ℝ→S→ℝ) (hT : Measurable (Function.uncurry T)) (n : ℕ) {C : ℝ} (hC : 0≤C)
    (hG : ∀p∈Icc a (a+1), ∀z, ‖T p z‖≤C*(1+‖z‖)^n) :
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let E := fun p => ∫ z, T p z ∂(retainedLower μ (t p))
    Integrable E ζ ∧ (∀ᵐ p ∂ζ, Integrable (T p) (retainedLower μ (t p))) := by
  intro ζ E
  let F := fun s : ℝ×(S×X) => T s.1 (retainedRead (t s.1) s.2)
  have hF : Measurable F := by
    apply hT.comp (f:=fun s : ℝ×(S×X) => (s.1,retainedRead (t s.1) s.2))
    unfold retainedRead OUGradientBudget.observedPair OUIntegratedMark.clock
    fun_prop
  have eq (p : ℝ) : E p = ∫ z : S×X, F (p,z) ∂μ.prod Γ := by
    exact integral_map (retainedRead_fixed_measurable _).aemeasurable
      ((hT.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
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
  refine ⟨hi,?_⟩
  filter_upwards [(h2.integrable (by norm_num)).prod_right_ae] with p hp
  exact (integrable_map_measure ((hT.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (retainedRead_fixed_measurable _).aemeasurable).2 hp
omit [DecidableEq I] [DecidableEq K] in
theorem mixed_join (μ : Measure S) [IsProbabilityMeasure μ] (hMom : HasMoment μ)
    {a : ℝ} (t : ℝ→ℝ) (htM : Measurable t) (htP : ∀p∈Icc a (a+1), 0≤t p)
    (L : ℝ→S→ℝ) (N : X→Y→L[ℝ]X) (hN : ContDiff ℝ 1 N) (hn : ∀x,‖N x‖≤1)
    (f : ℝ→S→Y) (n m : ℕ) {D C : ℝ} (hD : 0≤D) (hC : 0≤C)
    (hDN : ∀x, ‖fderiv ℝ N x‖≤D*(1+‖x‖)^n)
    (hf : ∀p∈Icc a (a+1), Differentiable ℝ (f p))
    (hmF : Measurable (fun s : ℝ×S => fderiv ℝ (f s.1) s.2))
    (hF : ∀p∈Icc a (a+1), ∀z, ‖fderiv ℝ (f p) z‖≤C*(1+‖z‖)^m)
    (A B : ℝ) :
    let w := fun p => momScore (L p)
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let ρ := fun p => retainedLower μ (t p)
    let EH := fun p => ∫z, hard L N f p z ∂ρ p
    let EE := fun p => ∫z, easy L N f p z ∂ρ p
    let EM := fun p => ∫z, hard L N f p z + easy L N f p z ∂ρ p
    (∀p∈Icc a (a+1), Differentiable ℝ (w p)) →
    Measurable (Function.uncurry w) →
    Measurable (fun s : ℝ×S => fderiv ℝ (w s.1) s.2) →
    (∀p∈Icc a (a+1), ∀z, ‖w p z‖≤D*(1+‖z‖)^n ∧ ‖fderiv ℝ (w p) z‖≤D*(1+‖z‖)^n) →
    (∫p, |EH p| ∂ζ) ≤ A → (∫p, |EE p| ∂ζ) ≤ B →
    Integrable EM ζ ∧ (∫p, |EM p| ∂ζ) ≤ A+B := by
  intro w ζ ρ EH EE EM hw hmw hmD hg hA hB
  let T := VisitHardActualAbsolute.jetHard N w f
  let R := VisitEasyRawJet.jet N w f
  have hT (p : ℝ) (hp : p∈Icc a (a+1)) : T p = hard L N f p := funext fun z =>
    VisitHardActualAbsolute.jet_eq L N f p z (hw p hp z)
  have hR (p : ℝ) (hp : p∈Icc a (a+1)) : R p = easy L N f p := funext fun z =>
    VisitEasyRawJet.jet_eq L N hN.differentiable_one f p z (hw p hp z) (hf p hp z)
  have ht := observation_integrable μ hMom t htM htP T
    (VisitHardActualAbsolute.jet_measurable N hN.continuous w f hmD hmF) (m+n)
    (by positivity : 0≤(Fintype.card I : ℝ)*(C*D))
    (VisitHardActualAbsolute.jet_growth N hn w f a n m hC hD (fun p hp z => (hg p hp z).2) hF)
  have hr := observation_integrable μ hMom t htM htP R
    (VisitEasyRawJet.jet_meas N hN w f hmw hmD hmF) ((n+n)+m)
    (by positivity : 0≤(Fintype.card (K×I) : ℝ)*((D+D*D)*C))
    (VisitEasyRawJet.jet_growth N hn w f a n m hD hC hDN hg hF)
  have hs : ∀ᵐ p ∂ζ, p∈Icc a (a+1) := ae_restrict_mem measurableSet_Icc
  have hiH : Integrable EH ζ := ht.1.congr (hs.mono fun p hp => by dsimp only [EH,ρ]; rw [hT p hp])
  have hiE : Integrable EE ζ := hr.1.congr (hs.mono fun p hp => by dsimp only [EE,ρ]; rw [hR p hp])
  have he : EM =ᵐ[ζ] EH+EE := by
    filter_upwards [hs,ht.2,hr.2] with p hp ht' hr'
    rw [hT p hp] at ht'
    rw [hR p hp] at hr'
    exact integral_add ht' hr'
  have hi : Integrable EM ζ := (hiH.add hiE).congr he.symm
  refine ⟨hi,(integral_mono_ae hi.abs (hiH.abs.add hiE.abs) ((he.mono fun p h => (congrArg abs h).le.trans (abs_add_le _ _)))).trans ?_⟩
  change (∫p, |EH p|+|EE p| ∂ζ) ≤ A+B
  rw [integral_add hiH.abs hiE.abs]
  exact add_le_add hA hB
end
end ColdStartV13.VisitGeneralMixedJoin
#print axioms ColdStartV13.VisitGeneralMixedJoin.mixed_join
