import ColdStartV13.GaussianSobolev
import ColdStartV13.OUGradientBudget
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Exact conditional pairing for arbitrary square-integrable marks
on a true upper-to-lower Gaussian row, including unbounded polynomial
tests allowed in Appendix B. -/
namespace ColdStartV13.VisitOUFibrePair
open MeasureTheory ProbabilityTheory Real Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open ColdStartV13.OUJointMark ColdStartV13.HeatMarkCoupling
open private clock_pos from ColdStartV13.OUIntegratedMark
open scoped ENNReal
noncomputable section
variable {I : Type*} [Fintype I]
local notation "Γ" => (stdGaussian (V I))
local notation "Ω" => (V I×V I)×V I

set_option maxHeartbeats 240000 in
theorem true_ou_fibre_pair (ν : Measure (V I)) [IsProbabilityMeasure ν] {t : ℝ}
    (ht : 0 < t) (f g : V I → ℝ) (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hF : MemLp f 2 ν) (hG : MemLp g 2 ((ν.prod Γ).map (observedPair t))) :
    (∫ y, ouMark ν f t y*g y ∂(ν.prod Γ).map (observedPair t)) =
      ∫ x, f x*(∫ z, g (observedPair t (x,z)) ∂Γ) ∂ν := by
  let νbig := coupledLaw ν
  let νlo := (ν.prod Γ).map (observedPair t)
  let Y := ouObserved (E:=V I) t
  let A := fun z : Ω => f (priorPoint z)
  let B := fun z : Ω => g (Y z)
  let C := fun z : Ω => ouMark ν f t (Y z)
  have hν : IsProbabilityMeasure νbig := by unfold νbig coupledLaw; infer_instance
  have hObs : Measurable (observedPair (E:=V I) t) := by unfold observedPair; fun_prop
  have hY : Measurable Y := hObs.comp measurable_fst
  have hMap : νbig.map Y = νlo := by
    have hE : Y = observedPair t ∘ Prod.fst := rfl
    unfold νbig coupledLaw
    rw [hE,←Measure.map_map hObs measurable_fst,
      Measure.map_fst_prod,measure_univ,one_smul]
  have hAl : MemLp A 2 νbig := (hF.comp_fst Γ).comp_fst Γ
  have hBl : MemLp B 2 νbig :=
    (memLp_map_measure_iff hg.aestronglyMeasurable hY.aemeasurable).mp (hMap.symm ▸ hG)
  have hA := hAl.integrable (by norm_num)
  have hAB : Integrable (A*B) νbig := hAl.integrable_mul hBl
  have hi : Integrable f ν := hF.integrable (by norm_num)
  let m := (inferInstance : MeasurableSpace (V I)).comap Y
  have hm := hY.comap_le
  have hCE : νbig[A | m] =ᵐ[νbig] C := ouMark_eq_condExp hf hi ht
  have hSm : StronglyMeasurable[m] B :=
    (hg.measurable.comp (comap_measurable Y)).stronglyMeasurable
  have hPull := condExp_mul_of_aestronglyMeasurable_right (m:=m) hSm.aestronglyMeasurable hAB hA
  have he : (∫ z, A z*B z ∂νbig) = ∫ z, C z*B z ∂νbig := by
    calc
      _ = ∫ z, νbig[A*B | m] z ∂νbig := (integral_condExp hm).symm
      _ = _ := integral_congr_ae (hPull.trans (hCE.mono (fun z hz => congrArg (fun r => r*B z) hz)))
  have hM : Continuous (ouMark ν f t) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let Z := fun z : V I => (clock t,exp t • z)
    have hZ : Continuous Z := by unfold Z; fun_prop
    exact (heatMark_differentiableAt hi (z:=Z x) (clock_pos ht)).continuousAt.comp hZ.continuousAt
  have hLow : (∫ y, ouMark ν f t y*g y ∂νlo) = ∫ z, C z*B z ∂νbig := by
    rw [←hMap]
    exact integral_map hY.aemeasurable (show AEStronglyMeasurable
      (fun y => ouMark ν f t y*g y) _ from (hM.stronglyMeasurable.mul hg).aestronglyMeasurable)
  have hABprod : (∫ z, A z*B z ∂νbig) =
      ∫ z : V I×V I, f z.1*g (observedPair t z) ∂ν.prod Γ := by
    let P := fun z : V I×V I => f z.1*g (observedPair t z)
    change (∫ z : Ω, P z.1 ∂((ν.prod Γ).prod Γ)) = ∫ z, P z ∂ν.prod Γ
    rw [integral_fun_fst (f:=P)]
    simp only [probReal_univ,one_smul]
  have hIX : Integrable (fun z : V I×V I => f z.1*g (observedPair t z)) (ν.prod Γ) := by
    have hY2 : MemLp (fun z : V I×V I => g (observedPair t z)) 2 (ν.prod Γ) :=
      (memLp_map_measure_iff hg.aestronglyMeasurable hObs.aemeasurable).mp hG
    exact (hF.comp_fst Γ).integrable_mul hY2
  change (∫ y, ouMark ν f t y*g y ∂νlo) = _
  rw [hLow,←he,hABprod,integral_prod _ hIX]
  simp_rw [integral_const_mul]

end
end ColdStartV13.VisitOUFibrePair

open ColdStartV13.VisitOUFibrePair
#print axioms true_ou_fibre_pair
