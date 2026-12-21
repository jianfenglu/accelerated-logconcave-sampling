import ColdStartV13.VisitTerminalGaussianScore
namespace ColdStartV13.VisitTerminalFreshDensity
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalSpatialMotion ColdStartV13.VisitTerminalGaussianScore
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitComplementDensity
noncomputable section
variable {C S E : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
def join : (Base S C E×E) ≃L[ℝ] Tape S C E := ContinuousLinearEquiv.prodAssoc ℝ _ _ _
def ambient (m:Measure (Base S C E)) : Measure (Tape S C E) :=
  (m.prod (volume : Measure E)).map (join (C:=C) (S:=S) (E:=E))
instance ambient_haar (m:Measure (Base S C E)) [m.IsAddHaarMeasure] : (ambient m).IsAddHaarMeasure :=
  (join (S:=S) (C:=C) (E:=E)).isAddHaarMeasure_map _
omit [FiniteDimensional ℝ S] in
/-- Adding the independent physical G gives exactly the Gaussian-product density used
in the score calculation, against its genuine fixed Haar volume. -/
theorem independent (m : Measure (Base S C E)) [m.IsAddHaarMeasure]
    (p : Base S C E→ℝ) (hp : Differentiable ℝ p) (hpos : ∀x,0<p x) :
    ((densityLaw m p).prod (stdGaussian E)).map (join (C:=C) (S:=S) (E:=E))=densityLaw (ambient m) (den p) := by
  let J := join (S:=S) (C:=C) (E:=E)
  have hJ := J.continuous.measurable
  have hD := (diff p hp).continuous.measurable
  rw [stdGaussian_eq_densityLaw]
  unfold densityLaw
  rw [prod_withDensity hp.continuous.measurable.ennreal_ofReal stdDensity_contDiff.continuous.measurable.ennreal_ofReal]
  ext s hs
  change ((m.prod (volume : Measure E)).withDensity _).map J s = _
  rw [Measure.map_apply hJ hs,withDensity_apply _ (hJ hs),withDensity_apply _ hs]
  change _=∫⁻x in s, ENNReal.ofReal (den p x) ∂(m.prod (volume : Measure E)).map J
  rw [setLIntegral_map hs hD.ennreal_ofReal hJ]
  apply setLIntegral_congr_fun (hJ hs)
  intro x _
  exact (ENNReal.ofReal_mul (hpos x.1).le).symm
end
end ColdStartV13.VisitTerminalFreshDensity
#print axioms ColdStartV13.VisitTerminalFreshDensity.independent
