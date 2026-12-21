import ColdStartV13.V0808MixedHeldNormalizedPosteriorScore

/-! The centered normalized position score on the actual face is the
restriction of the full absolute score. This lightweight seam does not
construct a law, import a clock theorem, or assume a per-side moment. -/
namespace ColdStartV13.V0808DirectCenteredUpperScore
open MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ENNReal Gradient MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.V0808InitialHeldSideHaar (face restore rootLift face_meas leftInv)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized sideMass)
open ColdStartV13.V0808MixedHeldNormalizedPosteriorScore (U)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "M" => State d n
local notation "Q" => A×(X×X)

/-- These are definitionally the stock absScore and fourth, without loading its chart transitives. -/
private abbrev absScore (f : M→ℝ) := fderiv ℝ (Real.log ∘ f)
private abbrev fourth (Γ : Measure M) (f : M→ℝ) := ∫⁻ y,ENNReal.ofReal (‖absScore f y‖^4) ∂Γ

def centered (j : Fin n) (f : M→ℝ) (J : A→X→ℝ) (q : Q) : X :=
  U (normalized j f q.1) (J q.1) q.2.1 q.2.2 - gradient (J q.1) q.2.1

theorem centered_eq (j : Fin n) (f : M→ℝ) (hF : Differentiable ℝ f) (hP : ∀ y,0<f y)
    (hB : ∀ a,0<sideMass j f a) (J : A→X→ℝ) (hJ : ∀ a,Differentiable ℝ (J a)) (q : Q) :
    centered j f J q=(toDual ℝ X).symm ((absScore f (restore j q)).comp (inl ℝ X A)) := by
  let L := inl ℝ X A
  let g := fun u : X=>(u,q.1+rootLift j q.2.2)
  have hg : HasFDerivAt g L q.2.1 :=
    (hasFDerivAt_id q.2.1).prodMk (hasFDerivAt_const _ _)
  have hh : HasFDerivAt (fun u=>Real.log (f (g u)))
      ((absScore f (restore j q)).comp L) q.2.1 :=
    ((hF.log (fun y=>(hP y).ne') (g q.2.1)).hasFDerivAt.comp q.2.1 hg)
  have hLog : (fun u : X=>Real.log (normalized j f q.1 (u,q.2.2))+J q.1 u)=
      (fun u : X=>Real.log (f (g u))+J q.1 u-Real.log (sideMass j f q.1)) := by
    funext u
    change Real.log (f (g u)/sideMass j f q.1)+J q.1 u=_
    rw [Real.log_div (hP (g u)).ne' (hB q.1).ne']
    ring
  have hFrac : fderiv ℝ (fun u : X=>Real.log (normalized j f q.1 (u,q.2.2))+J q.1 u)
      q.2.1 = (absScore f (restore j q)).comp L + fderiv ℝ (J q.1) q.2.1 := by
    rw [hLog]
    exact ((hh.add (hJ q.1 q.2.1).hasFDerivAt).sub_const _).fderiv
  change (toDual ℝ X).symm (fderiv ℝ _ q.2.1) -
    (toDual ℝ X).symm (fderiv ℝ (J q.1) q.2.1)=_
  rw [←map_sub,hFrac,add_sub_cancel_right]

/-- Transfer one global ambient moment to the old Γ and its exact face push.
The integrand is the literal centered normalized upper score even off the
support, and the theorem only integrates over the actual support. -/
theorem from_ambient (j : Fin n) (Γ : Measure M) (f : M→ℝ) (hF : ContDiff ℝ 2 f)
    (hP : ∀ y,0<f y) (hB : ∀ a,0<sideMass j f a)
    (J : A→X→ℝ) (hJ : ∀ a,Differentiable ℝ (J a)) {B : ℝ}
    (hB₀ : 0≤B) (h4 : fourth Γ f≤ENNReal.ofReal B) :
    let W := centered j f J
    let ν := Γ.map (face j)
    (Integrable (fun y=>‖W (face j y)‖^4) Γ ∧ (∫ y,‖W (face j y)‖^4 ∂Γ)≤B) ∧
      Integrable (fun q=>‖W q‖^4) ν ∧ (∫ q,‖W q‖^4 ∂ν)≤B := by
  intro W ν
  let L := inl ℝ X A
  have hW (q : Q) : W q=(toDual ℝ X).symm ((absScore f (restore j q)).comp L) :=
    centered_eq j f (hF.differentiable (by norm_num)) hP hB J hJ q
  have hD : Continuous (absScore f) :=
    (hF.log (fun y=>(hP y).ne')).continuous_fderiv (by norm_num)
  have hC : Continuous (fun y : M=>(absScore f y).comp L) :=
    Continuous.clm_comp hD continuous_const
  have hRestore : Continuous (restore (d:=d) j) := by
    change Continuous (fun q : Q=>(q.2.1,q.1+rootLift j q.2.2))
    exact continuous_snd.fst.prodMk
      (continuous_fst.add ((rootLift j).continuous.comp continuous_snd.snd))
  have hCont : Continuous W := by
    rw [funext hW]
    exact (toDual ℝ X).symm.continuous.comp (hC.comp hRestore)
  have hL : ‖L‖≤1 := opNorm_le_bound _ zero_le_one (fun x=>by simp [L])
  have hNorm (y : M) : ‖W (face j y)‖≤‖absScore f y‖ := by
    rw [hW,leftInv j y,LinearIsometryEquiv.norm_map]
    exact ((absScore f y).opNorm_comp_le L).trans
      (mul_le_of_le_one_right (absScore f y).opNorm_nonneg hL)
  have hM : StronglyMeasurable (fun q=>‖W q‖^4) := (hCont.norm.pow 4).stronglyMeasurable
  have hNm : ∀ᵐ q ∂ν,0≤‖W q‖^4 := ae_of_all _ (fun _=>by positivity)
  have hNonnegMeas : Measurable (fun q : Q=>ENNReal.ofReal (‖W q‖^4)) :=
    (hCont.measurable.norm.pow_const 4).ennreal_ofReal
  have hL4 : (∫⁻ q,ENNReal.ofReal (‖W q‖^4) ∂ν)≤ENNReal.ofReal B := by
    calc
      (∫⁻ q,ENNReal.ofReal (‖W q‖^4) ∂ν) =
          ∫⁻ y,ENNReal.ofReal (‖W (face j y)‖^4) ∂Γ :=
        lintegral_map (μ:=Γ) hNonnegMeas (face_meas j)
      _ ≤ fourth Γ f := lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hNorm y) 4))
      _ ≤ _ := h4
  have hI : Integrable (fun q=>‖W q‖^4) ν :=
    (lintegral_ofReal_ne_top_iff_integrable hM.aestronglyMeasurable hNm).1
      ((lt_of_le_of_lt hL4 ENNReal.ofReal_lt_top).ne)
  have hBd : (∫ q,‖W q‖^4 ∂ν)≤B :=
    (ENNReal.ofReal_le_ofReal_iff hB₀).1 (by
      rw [ofReal_integral_eq_lintegral_ofReal hI hNm]
      exact hL4)
  refine ⟨⟨(integrable_map_measure hM.aestronglyMeasurable (face_meas j).aemeasurable).1 hI,?_⟩,hI,hBd⟩
  rw [←integral_map (face_meas j).aemeasurable hM.aestronglyMeasurable]
  exact hBd

end
end ColdStartV13.V0808DirectCenteredUpperScore

#assert_standard_axioms ColdStartV13.V0808DirectCenteredUpperScore.centered_eq
#assert_standard_axioms ColdStartV13.V0808DirectCenteredUpperScore.from_ambient
#print axioms ColdStartV13.V0808DirectCenteredUpperScore.from_ambient
