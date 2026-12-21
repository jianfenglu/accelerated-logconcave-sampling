import ColdStartV13.VisitTerminalShearReferenceObserved
import ColdStartV13.VisitJointPhaseDensityPullback

namespace ColdStartV13.VisitTerminalShearActualDensity
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitJointPhaseDensityPullback (map_density_pullback)
open ColdStartV13.VisitTerminalShearReferenceLaw (shear volume_shear)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal
noncomputable section

variable {E O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace O]

def move (c : ℝ) : E×(E×O) ≃ᵐ (E×O)×E :=
  let h₁ : E×(E×O)≃ᵐ(E×E)×O := MeasurableEquiv.prodAssoc.symm
  let h₂ : (E×E)×O≃ᵐ(E×E)×O := MeasurableEquiv.prodCongr (shear c) (MeasurableEquiv.refl O)
  let h₃ : (E×E)×O≃ᵐ E×(E×O) := MeasurableEquiv.prodAssoc
  let h₄ : E×(E×O)≃ᵐ E×(O×E) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl E) MeasurableEquiv.prodComm
  let h₅ : E×(O×E)≃ᵐ(E×O)×E := MeasurableEquiv.prodAssoc.symm
  h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))

theorem move_apply (c : ℝ) (z : E×(E×O)) :
    move c z=((z.1+c • z.2.1,z.2.2),z.2.1) := rfl

theorem move_symm_apply (c : ℝ) (z : (E×O)×E) :
    (move c).symm z=(z.1.1-c • z.2,z.2,z.1.2) := rfl

/-- The actual affine shear and reorder preserve the genuine Haar
coordinates with the original observation measure; no determinant is
charged to either position or the discarded momentum. -/
theorem volume_move (c : ℝ) (m : Measure O) [SFinite m] :
    MeasurePreserving (move c) ((volume : Measure E).prod (volume.prod m))
      (((volume : Measure E).prod m).prod volume) := by
  let v : Measure E := volume
  have h₁ := MeasurePreserving.symm _ (measurePreserving_prodAssoc v v m)
  have h₂ : MeasurePreserving (Prod.map (shear c) (id:O→O))
      ((v.prod v).prod m) ((v.prod v).prod m) := by
    refine ⟨(shear c).measurable.prodMap measurable_id,?_⟩
    rw [←Measure.map_prod_map _ _ (shear c).measurable measurable_id,
      (volume_shear c).map_eq,Measure.map_id]
  have h₃ := measurePreserving_prodAssoc v v m
  have h₄ : MeasurePreserving (Prod.map (id:E→E) (Prod.swap:E×O→O×E))
      (v.prod (v.prod m)) (v.prod (m.prod v)) := by
    refine ⟨measurable_id.prodMap measurable_swap,?_⟩
    rw [←Measure.map_prod_map _ _ measurable_id measurable_swap,Measure.map_id,
      (Measure.measurePreserving_swap (μ:=v) (ν:=m)).map_eq]
  have h₅ := MeasurePreserving.symm _ (measurePreserving_prodAssoc v m v)
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

/-- Transport the actual positive joint (Y,N,O₀) density without
introducing a conditional normalization or rescaling the discarded
coordinate. This is the input to the exact D₂ fibre normalization. -/
theorem actual (c : ℝ) (m : Measure O) [SFinite m]
    (f : E×(E×O)→ℝ) (hf : Measurable f) :
    (densityLaw ((volume : Measure E).prod (volume.prod m)) f).map (move c) =
      densityLaw (((volume : Measure E).prod m).prod volume)
        (fun z=> f (z.1.1-c • z.2,z.2,z.1.2)) := by
  let g := fun z=>f ((move c).symm z)
  have hg : Measurable g := hf.comp (move c).symm.measurable
  have h := map_density_pullback ((volume : Measure E).prod (volume.prod m))
    (move c).measurable hg.ennreal_ofReal
  rw [(volume_move c m).map_eq] at h
  simp only [Function.comp_def,g,MeasurableEquiv.symm_apply_apply] at h
  simpa only [densityLaw,move_symm_apply] using h

end
end ColdStartV13.VisitTerminalShearActualDensity
#print axioms ColdStartV13.VisitTerminalShearActualDensity.actual
