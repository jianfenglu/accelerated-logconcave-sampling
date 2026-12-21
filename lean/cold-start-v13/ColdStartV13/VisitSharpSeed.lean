import ColdStartV13.VisitSharpPosition
import ColdStartV13.VisitSharpObservationKernel
import ColdStartV13.KineticCanonicalFisherHistoryCore
import ColdStartV13.KineticSeedScoreIdentity
import ColdStartV13.PosteriorMoments
import ColdStartV13.StandardAxiomAudit

/-! The unchanged position marginal gives the exact incoming Gaussian
Fisher at history zero, also after averaging over analysis precision. -/
namespace ColdStartV13.VisitSharpSeed
open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.RandomLengthDisintegration ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSharpObservationKernel ColdStartV13.OuterTableColumns
open ColdStartV13.KineticCanonicalFisherHistory ColdStartV13.HeatPosteriorUpper
open ColdStartV13.ExactLMCMixing ColdStartV13.EntropyJacobian
open private seed_fderiv_quadratic from ColdStartV13.KineticSeedScoreIdentity
open private lipschitz_memLp_of_id from ColdStartV13.PosteriorMoments
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {d p : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => (X × X)
local notation "Γ" => stdGaussian X

theorem zero_phase (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (h : Fin 0 → ℝ) :
    pastKernel F n ξ 0 h = (Γ).prod Γ := by
  let t : ℕ → ℝ × ℝ := fun _ => (0,0)
  calc
    pastKernel F n ξ 0 h = pastKernel F n ξ 0 (pastLengths 0 t) := congrArg _ (Subsingleton.elim _ _)
    _ = phaseLaw F n ξ t 0 := pastKernel_eq_frozenPhase F n ξ 0 t
    _ = _ := rfl

theorem observed_position (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (h : Fin j → ℝ) (r : ℝ) :
    (observe F n ξ j (h,r)).map Prod.fst = (pastKernel F n ξ j h).fst := by
  rw [observe_apply, momentumObservedLaw, Measure.map_map measurable_fst (by
    unfold observeMomentum
    fun_prop)]
  change ((pastKernel F n ξ j h).prod Γ).map (Prod.fst ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  rfl

theorem bracket_seed_position (F : Frame p q L X) (n : ℕ) (ξ L₀ : ℝ) (hL : 1 ≤ L₀)
    (h : Fin 0 → ℝ) :
    (bracketLaw F n ξ L₀ 0 h).map (fun w : ℝ × S => w.2.1) = Γ := by
  let J := (observe F n ξ 0).comap (fun r : ℝ => (h,r)) (measurable_const.prodMk measurable_id)
  let : IsProbabilityMeasure (bracketMeasure L₀) :=
    VisitBracketProbability.bracket_probability hL
  rw [bracketLaw_apply]
  change ((bracketMeasure L₀) ⊗ₘ J).map (Prod.fst ∘ Prod.snd) = _
  ext a ha
  rw [Measure.map_apply (measurable_fst.comp measurable_snd) ha,
    Measure.compProd_apply ((measurable_fst.comp measurable_snd) ha)]
  change (∫⁻ r, J r (Prod.fst ⁻¹' a) ∂bracketMeasure L₀) = Γ a
  have hq (r : ℝ) : J r (Prod.fst ⁻¹' a) = Γ a := by
    rw [show J r = observe F n ξ 0 (h,r) from rfl, ← Measure.map_apply measurable_fst ha,
      observed_position, zero_phase]
    unfold Measure.fst
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  simp only [hq,lintegral_const,measure_univ,mul_one]

theorem energy (F : Frame p q L X) (n : ℕ) (ξ L₀ : ℝ) (hL : 1 ≤ L₀)
    {V : X → ℝ} (hV : ContDiff ℝ 1 V) {C : NNReal}
    (hLip : LipschitzWith C (gradient V)) (h : Fin 0 → ℝ) :
    let U := fun w : ℝ × S => VisitSharpPosition.mark F n ξ V 0 (h,w)
    let M := bracketLaw F n ξ L₀ 0 h
    MemLp U 2 M ∧ (∫ w, ‖U w‖^2 ∂M) = canonicalFisher F n ξ V 0 h := by
  intro U M
  let f := fun x : X => gradient V x-x
  let g := fun w : ℝ×S => w.2.1
  have hg : Measurable g := measurable_fst.comp measurable_snd
  have hμ : M.map g = Γ := bracket_seed_position F n ξ L₀ hL h
  have hx : MemLp (id : X → X) 2 Γ := IsGaussian.memLp_two_id
  have hf : MemLp f 2 Γ := (lipschitz_memLp_of_id hLip hx).sub hx
  have hm : MemLp f 2 (M.map g) := hμ.symm ▸ hf
  refine ⟨hm.comp_of_map hg.aemeasurable,?_⟩
  have hQ : ContDiff ℝ 1 (quadratic (E:=X) 1) := by
    change ContDiff ℝ 1 ((1/2:ℝ) • (fun x : X => ‖x‖^2))
    exact ContDiff.const_smul (1/2:ℝ) (contDiff_norm_sq ℝ (E:=X))
  have hnorm : ∀ x : X, ‖f x‖ = ‖fderiv ℝ (gibbsLogRatio (quadratic 1) V) x‖ := by
    intro x
    unfold gibbsLogRatio
    rw [fderiv_add_const]
    change _ = ‖fderiv ℝ (V-quadratic 1) x‖
    rw [fderiv_sub (hV.differentiable_one x) (hQ.differentiable_one x),seed_fderiv_quadratic]
    have hd : f x = (toDual ℝ X).symm (fderiv ℝ V x-innerSL ℝ x) := by
      unfold f gradient
      rw [map_sub, show innerSL ℝ x = toDual ℝ X x from rfl,
        LinearIsometryEquiv.symm_apply_apply]
    rw [hd,LinearIsometryEquiv.norm_map]
  change (∫ w, ‖f (g w)‖^2 ∂M) = (gibbsFisher (quadratic 1) V Γ).toReal
  have hfm : AEStronglyMeasurable (fun x => ‖f x‖^2) (M.map g) := by
    rw [hμ]
    exact hf.norm.aestronglyMeasurable.pow 2
  rw [← integral_map hg.aemeasurable hfm, hμ]
  simp_rw [hnorm]
  exact (gibbsFisher_toReal _ _ hQ hV Γ).symm

end
end ColdStartV13.VisitSharpSeed


#assert_standard_axioms ColdStartV13.VisitSharpSeed.zero_phase
#assert_standard_axioms ColdStartV13.VisitSharpSeed.observed_position
#assert_standard_axioms ColdStartV13.VisitSharpSeed.bracket_seed_position
#assert_standard_axioms ColdStartV13.VisitSharpSeed.energy
