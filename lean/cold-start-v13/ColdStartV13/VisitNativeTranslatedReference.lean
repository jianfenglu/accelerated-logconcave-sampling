import ColdStartV13.VisitNativeAncestralDensity
import ColdStartV13.VisitNativePairAdjoints
import ColdStartV13.HeatDensitySourceTail
import Mathlib.MeasureTheory.Group.Prod
namespace ColdStartV13.VisitNativeTranslatedReference
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open ColdStartV13.RelativeDeBruijn ColdStartV13.HeatTail ColdStartV13.HeatEquation
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitJointPhaseDensityPullback
open ColdStartV13.VisitComplementDensity ColdStartV13.VisitArrayConditioning
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 400000

def shear {d n : ℕ} (D : ArraySpace n d →L[ℝ] Space d) : State d n ≃ᵐ State d n where
  toFun z := (z.1+D z.2,z.2)
  invFun z := (z.1-D z.2,z.2)
  left_inv x := Prod.ext (add_sub_cancel_right x.1 (D x.2)) rfl
  right_inv x := Prod.ext (sub_add_cancel x.1 (D x.2)) rfl
  measurable_toFun := (measurable_fst.add (D.continuous.measurable.comp measurable_snd)).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub (D.continuous.measurable.comp measurable_snd)).prodMk measurable_snd

theorem shear_preserves {d n : ℕ} (D : ArraySpace n d →L[ℝ] Space d) :
    MeasurePreserving (shear D) (vol d n) (vol d n) := by
  let vX := volume (α:=Space d)
  let vA := volume (α:=ArraySpace n d)
  have h : MeasurePreserving (fun z : ArraySpace n d × Space d => (z.1,D z.1+z.2))
      (vA.prod vX) (vA.prod vX) :=
    (MeasurePreserving.id vA).skew_product ((D.continuous.measurable.comp measurable_fst).add measurable_snd)
      (Eventually.of_forall fun z => map_add_left_eq_self vX (D z))
  have he : (shear D : State d n → State d n) =
      Prod.swap ∘ ((fun z : ArraySpace n d × Space d => (z.1,D z.1+z.2)) ∘ Prod.swap) := by
    funext z
    exact Prod.ext (add_comm _ _) rfl
  rw [he]
  exact (measurePreserving_swap (μ:=vA) (ν:=vX)).comp
    (h.comp (measurePreserving_swap (μ:=vX) (ν:=vA)))

def ref {d n : ℕ} (P : Measure (Space d)) (v : ℝ) (D : ArraySpace n d →L[ℝ] Space d) (z : State d n) :=
  density P v (z.1+D z.2) * stdDensity z.2

/-- In native original X rather than translated Y, the logarithmic
reference in the manuscript is the density of a shear of the actual
positive-variance convolution, times the standard Gaussian on the
entire already-observed array, including the spare. -/
theorem reference_density {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P]
    {v : ℝ} (hv : 0 < v) (D : ArraySpace n d →L[ℝ] Space d) :
    ((heatLaw P v).prod (stdGaussian (ArraySpace n d))).map (shear D).symm =
      densityLaw (vol d n) (ref P v D) ∧ ContDiff ℝ 2 (ref P v D) ∧ ∀ y,0<ref P v D y := by
  let F : State d n → ℝ := pairDensity (E:=ArraySpace n d) (density P v)
  obtain ⟨hS,hP⟩ := gaussian_density_contDiff_pos P hv
  have hF : ContDiff ℝ 2 F := pairDensity_contDiff _ hS
  have hG : (heatLaw P v).prod (stdGaussian (ArraySpace n d)) = densityLaw (vol d n) F := by
    rw [heatLaw_eq_densityLaw P hv]
    exact densityLaw_prod_stdGaussian _ hS.continuous.measurable (fun z => (hP z).le)
  have hT : ContDiff ℝ 2 (shear D) :=
    (contDiff_fst (E:=Space d) (F:=ArraySpace n d)).add (D.contDiff.comp contDiff_snd) |>.prodMk contDiff_snd
  have hPull := map_density_pullback (vol d n) (shear D).measurable hF.continuous.measurable.ennreal_ofReal
  change (densityLaw (vol d n) (ref P v D)).map (shear D) = densityLaw ((vol d n).map (shear D)) F at hPull
  rw [(shear_preserves D).map_eq] at hPull
  have h := congrArg (Measure.map (shear D).symm) hPull
  rw [Measure.map_map (shear D).symm.measurable (shear D).measurable,
    show (shear D).symm ∘ (shear D) = id from funext (shear D).symm_apply_apply,Measure.map_id] at h
  refine ⟨(congrArg (Measure.map (shear D).symm) hG).trans h.symm,?_,fun y => mul_pos (hP _) (stdDensity_pos _)⟩
  change ContDiff ℝ 2 (F ∘ (shear D))
  exact hF.comp hT

theorem ratio_jets {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P]
    {v : ℝ} (hv : 0<v) (D : ArraySpace n d →L[ℝ] Space d)
    (g : State d n→ℝ) (hg : ContDiff ℝ 2 g) (hp : ∀ y, 0<g y) :
    let R := fun y => Real.log (g y / ref P v D y)
    ContDiff ℝ 2 R ∧ ContDiff ℝ 1 (fderiv ℝ R) ∧ ∀ y, IsSymmSndFDerivAt ℝ R y := by
  intro R
  obtain ⟨_,hRef,hPos⟩ := reference_density P hv D
  have hR : ContDiff ℝ 2 R := (hg.div hRef (fun y => (hPos y).ne')).log (fun y => (div_pos (hp y) (hPos y)).ne')
  exact ⟨hR,hR.fderiv_right (m:=1) (by norm_num),fun y => hR.contDiffAt.isSymmSndFDerivAt (by simp)⟩

end
end ColdStartV13.VisitNativeTranslatedReference
#print axioms ColdStartV13.VisitNativeTranslatedReference.reference_density
#print axioms ColdStartV13.VisitNativeTranslatedReference.ratio_jets
