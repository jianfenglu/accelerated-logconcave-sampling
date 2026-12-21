import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitDriverReadout
import ColdStartV13.PhysicalLengthReplay
import ColdStartV13.VisitGaussianFreshness

/-! The actual scalar-address initialization, not a fresh surrogate,
has precisely the two independent standard Gaussian components of
the kinetic proof's seed law. -/
namespace ColdStartV13.VisitDriverSeed
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitDriverReadout ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitScheduledDriver ColdStartV13.VisitController
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianFreshness
open ColdStartV13.PhysicalLengthReplay
open scoped ProbabilityTheory
noncomputable section

theorem actual_seed_law (d : ℕ) : (baseMeasure d).map (seed (d:=d))=seedLaw d := by
  let f := fun ω : Realization d => toLp 2 (readVector ω (.firstX (p:=0))) 
  let g := fun ω : Realization d => toLp 2 (readVector ω (.firstP (p:=0)))
  let A : Fin d→Address d := fun i => .inr (⟨0,.firstX⟩,i)
  let B : Fin d→Address d := fun i => .inr (⟨0,.firstP⟩,i)
  have hD (i j : Fin d) : A i≠B j := by
    intro h
    have hm := congrArg Prod.fst (Sum.inr.inj h)
    have he : VectorTag.firstX (p:=0)=VectorTag.firstP (p:=0) :=
      eq_of_heq (Sigma.mk.inj_iff.mp hm).2
    cases he
  have hm : Measurable (toLp 2 : Vec d→Space d) := by fun_prop
  have hf : Measurable f := hm.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  have hg : Measurable g := hm.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  have hI : IndepFun f g (baseMeasure d) := addressGroups_after_maps A B hD _ _ hm hm
  change (baseMeasure d).map (fun ω => (f ω,g ω))=_
  rw [hI.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  exact congrArg₂ Measure.prod (vector_standard_withLp (d:=d) (.firstX (p:=0))).map_eq
    (vector_standard_withLp (d:=d) (.firstP (p:=0))).map_eq

end
end ColdStartV13.VisitDriverSeed

#print axioms ColdStartV13.VisitDriverSeed.actual_seed_law

#assert_standard_axioms ColdStartV13.VisitDriverSeed.actual_seed_law
