import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw
import ColdStartV13.VisitActualNativeMomentumEnergy

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthNativeMark
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitActualPhaseMomentumL2 (fibre_score score continuous_score)
open ColdStartV13.VisitFullMomentumHeatScore (normalizedMomentumScore)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitSparePhysical (precisionGain)
open scoped ENNReal ContDiff
noncomputable section
variable {d grid H h : ℕ}
local notation "X" => Space d
local notation "S" => State d (M grid h)

/-- On the genuine retained position marginal, the normalized observed
mark of the selected likelihood on this very chart is the exact
conditional score of the chart's wide physical input. Both are
identified for every full array at each good retained x. -/
theorem at_keep (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hg : 1≤grid)
    (ζ : Reduction grid H) (hH : H=h+1) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (E : S≃S)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let β := precisionGain p
    let b := column (hH ▸ ζ : Reduction grid (h+1)) s p
    let e := full β (retained grid H ζ s)
    ∀ᵐ x ∂Λ.fst,∀ y : ArraySpace (Total grid H+1) d,
      observedMark k p b E (E (take hH (x,y)))=z (Λ.condKernel x) β (normalizedRead β e y) := by
  subst H
  intro β b e
  have hR := (VisitStackAuxiliaryFixedLengthColumn.actual (d:=d) hg ζ hs hp).2.1
  filter_upwards [fibre_score Λ hp k hk hkP hLaw] with x hx
  intro y
  unfold observedMark
  rw [E.symm_apply_apply]
  change (toDual ℝ X).symm (score k p (x,(lift b).adjoint (keep (select (p:=grid) (h:=h)) y)))=
    z (Λ.condKernel x) β (normalizedRead β e y)
  rw [←hR y,hx]
  exact map_smul (toDual ℝ X).symm _ _

theorem continuous_mark {m : ℕ} (p : ℝ) (b : Fin m→ℝ) (E : State d m≃State d m)
    (hI : Continuous E.symm) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v) :
    Continuous (observedMark k p b E) :=
  (toDual ℝ X).symm.continuous.comp ((continuous_score k hk hkP p).comp
    ((continuous_fst.prodMk ((lift b).adjoint.continuous.comp continuous_snd)).comp hI))

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthNativeMark
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthNativeMark.at_keep
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark
