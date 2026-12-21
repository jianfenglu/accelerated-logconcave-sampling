import ColdStartV13.VisitGainTimePhaseBallMass

/-! The actual phase-whitening operator is uniformly bounded on the
same compact physical precision interval that supplied the common ball.
The apparent extension by max is only used to derive continuity. -/
namespace ColdStartV13.VisitGainTimeWhiteOperatorWindow
open Set Filter
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (physical_observation_variance)
open ColdStartV13.VisitActualCanonicalPhaseLikelihood (noise whiteLinear whiteLinear_cont)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitGainTimePhaseBallMass (admitted)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section

theorem noise_pos {ξ p : ℝ} (hξ : 0<ξ) (hp : 10≤p) : 0<noise ξ p := by
  obtain ⟨hβ,_,hβ₂⟩ := precisionGain_bounds hp
  have hβ₁ : precisionGain p≤1 := (sq_le_sq₀ hβ.le zero_le_one).mp (by simpa using hβ₂)
  exact (physical_observation_variance hξ hβ.le hβ₁).1

theorem actual {d : ℕ} (b : ℝ) {ξ lo hi : ℝ} (hξ : 0<ξ) (hlo : 10≤lo) :
    ∃ M≥1,∀ p∈Icc lo hi,‖whiteLinear (d:=d) b (noise ξ p)⁻¹‖≤M := by
  let β := precisionGain ∘ admitted
  let η := noise ξ ∘ admitted
  let W := fun p=>whiteLinear (d:=d) b (η p)⁻¹
  have hA : Continuous admitted := continuous_id.max continuous_const
  have hβ : Continuous β := by
    change Continuous (fun p=>Real.sqrt (admitted p/(1+admitted p)))
    exact Real.continuous_sqrt.comp (hA.div (continuous_const.add hA) (fun p=>by
      have h : 10≤admitted p := le_max_right _ _
      linarith))
  have hη : Continuous η :=
    Real.continuous_sqrt.comp (continuous_const.sub ((hβ.pow 2).div_const (1+ξ)))
  have hη' : Continuous (fun p=>(η p)⁻¹) := hη.inv₀
    (fun p=>(noise_pos hξ (le_max_right _ _ : 10≤admitted p)).ne')
  have hW : Continuous W := (whiteLinear_cont b).comp hη'
  have hK : IsCompact (Icc lo hi) := isCompact_Icc
  obtain ⟨M,hM⟩ := hK.bddAbove_image (continuous_norm.comp hW).continuousOn
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro p hp
  have hclip : admitted p=p := max_eq_left (hlo.trans hp.1)
  have hWp : ‖W p‖≤M := hM ⟨p,hp,rfl⟩
  simpa only [W,η,Function.comp_apply,hclip] using hWp.trans (le_max_right 1 M)

#print axioms noise_pos
#print axioms actual
end
end ColdStartV13.VisitGainTimeWhiteOperatorWindow
