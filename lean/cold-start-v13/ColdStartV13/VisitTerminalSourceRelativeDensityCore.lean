import ColdStartV13.VisitArrayConditioning
import ColdStartV13.VisitJointPhaseDensityPullback
import ColdStartV13.StandardAxiomAudit

/-! The actual fixed Haar chart, density, and pullback in the two physical
coordinates, independent of the subsequent spatial-score estimate. -/
namespace ColdStartV13.VisitTerminalSourceRelativeDensity
open MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitJointPhaseDensityPullback (map_density_pullback)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal
noncomputable section
local notation "X" => Space

def unpack (d:ℕ):Joint (X d)≃L[ℝ](X d×X d):=WithLp.prodContinuousLinearEquiv 2 ℝ (X d) (X d)
def haar (d:ℕ):Measure (X d×X d):=(volume:Measure (Joint (X d))).map (unpack d)
instance (d:ℕ):(haar d).IsAddHaarMeasure:=(unpack d).isAddHaarMeasure_map _
def dens {d:ℕ}(f:Joint (X d)→ℝ):X d×X d→ℝ:=f ∘ (unpack d).symm

/-- The density is exact on one fixed additive Haar measure in the original
two physical coordinates. No numerical approximation or choice of an
unrelated density version. -/
theorem original {d:ℕ}(μ:Measure (X d×X d))(f:Joint (X d)→ℝ)(hf:Continuous f)
    (law:μ.map (WithLp.toLp 2)=densityLaw volume f):
    μ=densityLaw (haar d) (dens f):=by
  let C:=unpack d
  have hm:=congrArg (Measure.map C) law
  change (μ.map C.symm).map C=(densityLaw volume f).map C at hm
  rw [Measure.map_map C.continuous.measurable C.symm.continuous.measurable,
    show (C:Joint (X d)→X d×X d) ∘ C.symm=id from funext C.apply_symm_apply,Measure.map_id] at hm
  rw [hm]
  unfold densityLaw haar
  have hp:Measurable (fun y=>ENNReal.ofReal (dens f y)):=
    (hf.comp C.symm.continuous).measurable.ennreal_ofReal
  rw [←map_density_pullback volume C.continuous.measurable hp]
  congr 1

end
end ColdStartV13.VisitTerminalSourceRelativeDensity

#assert_standard_axioms ColdStartV13.VisitTerminalSourceRelativeDensity.unpack
#assert_standard_axioms ColdStartV13.VisitTerminalSourceRelativeDensity.haar
#assert_standard_axioms ColdStartV13.VisitTerminalSourceRelativeDensity.dens
#assert_standard_axioms ColdStartV13.VisitTerminalSourceRelativeDensity.original
