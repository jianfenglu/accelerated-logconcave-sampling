import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.KineticSmoothedPhaseEntropy
import ColdStartV13.KineticUnitReference
import ColdStartV13.ActualMeanSlope
import ColdStartV13.V13PosteriorForce
import ColdStartV13.StandardAxiomAudit

/-! Finite entropy of each original refreshed history. Unlike an averaged-history
bound, this uses the last physical two-noise update for the given history. -/
namespace ColdStartV13.V0806SignedHistoryFinite
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ColdStartV13.GibbsCurvature ColdStartV13.HeatTail
open ColdStartV13.ComparisonMomentStep ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ModerateInitializationEntropy (J)
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open scoped ENNReal
noncomputable section

theorem actual {d : ℕ} (D : Data d) (h : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step : ℕ) :
    klDiv (phaseLaw D.frame h ξ hist (step+1))
      ((heatLaw (gibbs (scaledPotential D.U D.a)) 1).prod (stdGaussian (Space d))) ≠ ⊤ := by
  let W := scaledPotential D.U D.a
  let old := phaseLaw D.frame h ξ hist step
  let b := length (hist step).1 (hist step).2
  let β := beforeNoiseLaw old (baseLaw D.p (h+1) d) b
    (frozenImpulse D.frame h (hist step).1 (hist step).2)
  let : IsProbabilityMeasure old := (phaseLaw_hasMoment D.frame h ξ hist step).1
  obtain ⟨c,hc⟩ := frozenImpulse_lipschitz D.frame h (hist step).1 (hist step).2
  let : IsProbabilityMeasure β := beforeNoiseLaw_probability _ _ _ hc
  have hi : Integrable (fun x=>Real.exp (-W x)) volume := scaled_integrable D.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le D.hk)) D.hsc D.hU.continuous D.x₀ D.hmode)
  have hw : Continuous W := by
    change Continuous (fun x : Space d=>D.U (Real.sqrt D.a • x))
    exact D.hU.continuous.comp (show Continuous (fun x : Space d=>Real.sqrt D.a • x) by fun_prop)
  have ha : 0<D.a*D.κ⁻¹ := mul_pos D.pars.1 (inv_pos.mpr (zero_lt_one.trans_le D.hk))
  obtain ⟨hV,hIV,_,hVL,_,hTarget⟩ := KineticUnitReference.actual_unit_reference hw hi ha
    (ColdStartV13.V13PosteriorForce.scaled_strongConvexOn D.pars.1.le D.hsc)
  have hb := ScheduledComparisonLaw.length_pos (hist step).1 (hist step).2
  have hm : MemLp (id : (Space d×Space d)→(Space d×Space d)) 2 (noisyPhase β b ξ) :=
    ActualMeanSlope.hasMoment_memLp_two _ (phaseLaw_hasMoment D.frame h ξ hist (step+1)).2
  have hBound := KineticSmoothedPhaseEntropy.noisy_phase_kl_bound β hξ hb.le
    (sq_pos_of_pos hb) (le_refl _) hV hVL hIV hm
  change klDiv (noisyPhase β b ξ) ((heatLaw (gibbs W) 1).prod _) ≠ ⊤
  rw [hTarget]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound

end
end ColdStartV13.V0806SignedHistoryFinite
#assert_standard_axioms ColdStartV13.V0806SignedHistoryFinite.actual
#print axioms ColdStartV13.V0806SignedHistoryFinite.actual
