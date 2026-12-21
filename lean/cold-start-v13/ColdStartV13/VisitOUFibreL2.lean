import ColdStartV13.VisitOUFibrePair
import ColdStartV13.OUProjection

/-! Genuine positive-time OU posterior projection is L² contractive
under the original observation law. -/
namespace ColdStartV13.VisitOUFibreL2
open MeasureTheory ProbabilityTheory Filter Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open ColdStartV13.OUJointMark ColdStartV13.HeatMarkCoupling ColdStartV13.OUProjection
open private clock_pos from ColdStartV13.OUIntegratedMark
open scoped ProbabilityTheory MeasureTheory
noncomputable section

variable {I F : Type*} [Fintype I] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
local notation "X" => V I
local notation "Γ" => (stdGaussian X)
local notation "Ω" => (X×X)×X

omit [CompleteSpace F] in
theorem ou_mark_continuous (ν : Measure X) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0<t) (f : X→F) (hI : Integrable f ν) :
    Continuous (ouMark ν f t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let Z := fun z : X => (clock t,exp t • z)
  have hZ : Continuous Z := by unfold Z; fun_prop
  exact (heatMark_differentiableAt hI (z:=Z x) (clock_pos ht)).continuousAt.comp hZ.continuousAt

theorem ou_mark_norm_square (ν : Measure X) [IsProbabilityMeasure ν] {t : ℝ} (ht : 0<t)
    (f : X→F) (hfM : StronglyMeasurable f) (hf : MemLp f 2 ν) :
    let νlo := (ν.prod Γ).map (observedPair t)
    MemLp (ouMark ν f t) 2 νlo ∧
    (∫ y, ‖ouMark ν f t y‖^2 ∂νlo) ≤ ∫ x, ‖f x‖^2 ∂ν := by
  intro νlo
  let νbig := coupledLaw ν
  let Y := ouObserved (E:=X) t
  let A := fun z : Ω => f (priorPoint z)
  let C := fun z : Ω => ouMark ν f t (Y z)
  have hmC := (ou_mark_continuous ν ht f (hf.integrable (by norm_num))).stronglyMeasurable
  have hν : IsProbabilityMeasure νbig := by unfold νbig coupledLaw; infer_instance
  have hObs : Measurable (observedPair (E:=X) t) := by unfold observedPair; fun_prop
  have hY : Measurable Y := hObs.comp measurable_fst
  have hMap : νbig.map Y = νlo := by
    have hE : Y = observedPair t ∘ Prod.fst := rfl
    unfold νbig coupledLaw
    rw [hE,←Measure.map_map hObs measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  have hA : MemLp A 2 νbig := (hf.comp_fst Γ).comp_fst Γ
  let m := (inferInstance : MeasurableSpace X).comap Y
  have hm := hY.comap_le
  have hCE : νbig[A | m] =ᵐ[νbig] C := ouMark_eq_condExp hfM (hf.integrable (by norm_num)) ht
  have hF : MemLp C 2 νbig := (memLp_condExp hm hA).ae_eq hCE
  have hI : (∫ y, ‖ouMark ν f t y‖^2 ∂νlo) =
      ∫ z, ‖νbig[A | m] z‖^2 ∂νbig := by
    calc
      _ = ∫ z, ‖C z‖^2 ∂νbig := by
        rw [← hMap]
        exact integral_map hY.aemeasurable (show AEStronglyMeasurable
          (fun y => ‖ouMark ν f t y‖^2) _ from (hmC.norm.pow 2).aestronglyMeasurable)
      _ = _ := integral_congr_ae (hCE.symm.mono fun z hz => congrArg (fun x : F => ‖x‖^2) hz)
  have hR : (∫ z : Ω, ‖A z‖^2 ∂νbig) = ∫ x, ‖f x‖^2 ∂ν := by
    let k : X→ℝ := fun x => ‖f x‖^2
    let j : X×X→ℝ := fun z => k z.1
    change (∫ z : Ω, j z.1 ∂((ν.prod Γ).prod Γ)) = ∫ x, k x ∂ν
    rw [integral_fun_fst (f:=j)]
    unfold j
    rw [integral_fun_fst (f:=k)]
    simp only [probReal_univ,one_smul]
  refine ⟨?_,?_⟩
  · rw [←hMap]
    exact (memLp_map_measure_iff hmC.aestronglyMeasurable hY.aemeasurable).mpr hF
  · rw [hI,←hR]
    have hh := integral_sq_norm_sub_condExp hm hA
    have hn : 0 ≤ ∫ z, ‖A z-νbig[A | m] z‖^2 ∂νbig := integral_nonneg fun z => sq_nonneg _
    linarith only [hh,hn]

end
end ColdStartV13.VisitOUFibreL2
