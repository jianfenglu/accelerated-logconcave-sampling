import ColdStartV13.StandardAxiomAudit
import ColdStartV13.SourcePlaneMomentUse

/-! Gaussian-seed Fisher identity: retained independent reference
momentum changes neither the smooth positional likelihood derivative
nor its second moment. -/
namespace ColdStartV13.SourceSeedFisher
open MeasureTheory ProbabilityTheory InformationTheory Filter InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.HeatPosteriorUpper
open ColdStartV13.SourcePlaneMomentUse ColdStartV13.SourceShiftedPlane ColdStartV13.EntropyJacobian
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem product_gibbs_positionFisher {U V : E→ℝ} (hU : ContDiff ℝ 1 U)
    (hV : ContDiff ℝ 1 V)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (hTail : DensityTail (normalizedDensity U)) {L : NNReal}
    (hLip : LipschitzWith L (fderiv ℝ V)) (γ : Measure E) [IsProbabilityMeasure γ] :
    let p := gibbs U
    let q := gibbs V
    let J := p.prod γ
    let R := gibbsLogRatio U V ∘ Prod.fst
    llr J (q.prod γ) =ᵐ[J] R ∧
      Integrable (fun z : E×E => ‖gradient (fun y => R (y,z.2)) z.1‖^2) J ∧
      (gibbsFisher U V p).toReal =
        ∫ z : E×E, ‖gradient (fun y => R (y,z.2)) z.1‖^2 ∂J := by
  intro p q J R
  let : IsProbabilityMeasure p := gibbs_probability hIU
  let : IsProbabilityMeasure q := gibbs_probability hIV
  have hAC : p ≪ q :=
    (tilted_absolutelyContinuous _ _).trans (absolutelyContinuous_tilted hIV)
  let rn := fun z : E×E => p.rnDeriv q z.1
  have hACJ : J ≪ q.prod γ := hAC.prod (Measure.AbsolutelyContinuous.rfl)
  have hWith : (q.prod γ).withDensity rn = J := by
    rw [← prod_withDensity_left (Measure.measurable_rnDeriv p q), Measure.withDensity_rnDeriv_eq _ _ hAC]
  have hRN : J.rnDeriv (q.prod γ) =ᵐ[J] rn := by
    apply hACJ.ae_eq
    rw [← hWith]
    exact Measure.rnDeriv_withDensity _ ((Measure.measurable_rnDeriv p q).comp measurable_fst)
  have hRN' : llr J (q.prod γ) =ᵐ[J] (llr p q) ∘ Prod.fst :=
    hRN.mono fun _ h => congrArg (fun r : ℝ≥0∞ => Real.log r.toReal) h
  have hpF : J.map Prod.fst = p := by rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hGibbsRN : ∀ᵐ x ∂J.map Prod.fst, llr p q x = gibbsLogRatio U V x := by
    rw [hpF]; exact gibbsLogRatio_ae U V hU.continuous hIU hIV
  refine ⟨hRN'.trans (ae_of_ae_map measurable_fst.aemeasurable hGibbsRN),?_⟩
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hG (x : E) : gradient (gibbsLogRatio U V) x = gradient V x-gradient U x := by
    have hd : fderiv ℝ (gibbsLogRatio U V) x = fderiv ℝ V x-fderiv ℝ U x := by
      unfold gibbsLogRatio
      rw [fderiv_add_const]
      exact fderiv_sub (hV.differentiable_one x) (hU.differentiable_one x)
    unfold gradient
    rw [hd,map_sub]
  obtain ⟨hLp,_,hF⟩ := actual_fisher_finite hU hV hIU hTail hLip
  have hI := (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).1 hLp
  have hJ : Integrable (fun z : E×E => ‖gradient V z.1-gradient U z.1‖^2) J := hI.comp_fst γ
  change Integrable (fun z : E×E => ‖gradient (gibbsLogRatio U V) z.1‖^2) J ∧
    (gibbsFisher U V p).toReal = ∫ z : E×E, ‖gradient (gibbsLogRatio U V) z.1‖^2 ∂J
  simp_rw [hG]
  refine ⟨hJ,?_⟩
  have hMapI : AEStronglyMeasurable (fun x => ‖gradient V x-gradient U x‖^2) (J.map Prod.fst) := by
    rw [hpF]; exact hI.aestronglyMeasurable
  rw [hF]
  change (∫ x, ‖gradient V x-gradient U x‖^2 ∂p) = _
  rw [← hpF,integral_map measurable_fst.aemeasurable hMapI]

end
end ColdStartV13.SourceSeedFisher

#assert_standard_axioms ColdStartV13.SourceSeedFisher.product_gibbs_positionFisher
