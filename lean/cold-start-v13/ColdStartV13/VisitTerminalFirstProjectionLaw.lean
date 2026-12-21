import ColdStartV13.VisitTerminalFirstProjectionReference
import ColdStartV13.VisitJointPhaseDensityPullback
import ColdStartV13.VisitComplementDensity

namespace ColdStartV13.VisitTerminalFirstProjectionLaw
open MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitTerminalFirstProjectionReference (read read_apply)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_contDiff stdDensity_pos stdGaussian_eq_densityLaw)
open ColdStartV13.VisitJointPhaseDensityPullback (map_density_pullback)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal
noncomputable section

variable {Y X E : Type*} [MeasurableSpace Y]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact positive input density for the first discarded component,
on its own orthogonal complement Haar measure. The retained
reference preserves the original Y Gibbs and the two physical
Gaussian rows. Starting from the original joint relative density
avoids introducing an arbitrary Jacobian or an ambient singular law. -/
theorem actual (ν : Measure Y) [IsProbabilityMeasure ν]
    (Q : WithLp 2 (X×X)→L[ℝ]E)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ (WithLp 2 (X×X)))
    (P : Measure (Y×E)) (ℓ : Y×E→ℝ) (hm : Measurable ℓ)
    (hP : P=densityLaw (ν.prod (stdGaussian E)) ℓ) :
    let T := read (Y:=Y) Q hQ
    let r := ν.prod ((stdGaussian X).prod (stdGaussian X))
    let g := fun z : (Y×(X×X))×Complement Q=>ℓ (T.symm z)*stdDensity z.2
    P.map T=densityLaw (r.prod (volume : Measure (Complement Q))) g := by
  intro T r g
  let γ := stdGaussian (Complement Q)
  let m : Measure (Complement Q) := volume
  let G := fun z : (Y×(X×X))×Complement Q=>ENNReal.ofReal (ℓ (T.symm z))
  have hG : Measurable G := (hm.comp T.symm.measurable).ennreal_ofReal
  have hR : (ν.prod (stdGaussian E)).map T=r.prod γ :=
    VisitTerminalFirstProjectionReference.actual ν Q hQ
  have hh := map_density_pullback (ν.prod (stdGaussian E)) T.measurable hG
  rw [hR] at hh
  simp only [Function.comp_def,G,MeasurableEquiv.symm_apply_apply] at hh
  rw [hP]
  change (densityLaw (ν.prod (stdGaussian E)) ℓ).map T=densityLaw (r.prod m) g
  unfold densityLaw
  rw [hh]
  change (r.prod γ).withDensity G = _
  have hdm : Measurable (fun n : Complement Q=>ENNReal.ofReal (stdDensity n)) :=
    stdDensity_contDiff.continuous.measurable.ennreal_ofReal
  have hdm' : Measurable (fun z : (Y×(X×X))×Complement Q=>ENNReal.ofReal (stdDensity z.2)) :=
    hdm.comp measurable_snd
  rw [show γ=m.withDensity (fun n=>ENNReal.ofReal (stdDensity n)) from stdGaussian_eq_densityLaw,
    prod_withDensity_right hdm,
    ←withDensity_mul _ hdm' hG]
  apply withDensity_congr_ae
  exact ae_of_all _ fun z=>by
    change ENNReal.ofReal (stdDensity z.2)*ENNReal.ofReal (ℓ (T.symm z))=
      ENNReal.ofReal (ℓ (T.symm z)*stdDensity z.2)
    rw [←ENNReal.ofReal_mul (stdDensity_pos _).le,mul_comm]

end
end ColdStartV13.VisitTerminalFirstProjectionLaw
#print axioms ColdStartV13.VisitTerminalFirstProjectionLaw.actual
