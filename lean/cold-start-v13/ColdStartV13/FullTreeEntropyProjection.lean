import ColdStartV13.VisitRankOneGaussian
import ColdStartV13.HeatLawSemigroup
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! Exact full-tree reference projection to the unrefreshed physical
phase. The dispersed position uses the same array as the momentum. -/
namespace ColdStartV13.FullTreeEntropyProjection
open MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitRankOneGaussian ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.HeatLawSemigroup
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {A E : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

open Lean Elab Term Meta in
local elab "rank_one_atom%" nm:ident : term => do
  let mod := `ColdStartV13.VisitRankOneGaussian
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ nm.getId))

def residualRead (J K : E →L[ℝ] A) (s : ℝ) : A →L[ℝ] E :=
  s • J.adjoint-K.adjoint

def treeRead (J K : E →L[ℝ] A) (c s : ℝ) (z : E×A) : E×E :=
  (z.1+c • residualRead J K s z.2,J.adjoint z.2)

theorem treeRead_measurable (J K : E →L[ℝ] A) (c s : ℝ) :
    Measurable (treeRead J K c s) := by
  unfold treeRead
  fun_prop

set_option maxHeartbeats 600000 in
theorem gaussian_projection_pair (J K : E →L[ℝ] A) {s : ℝ}
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ E)
    (hK : K.adjoint.comp K = ContinuousLinearMap.id ℝ E)
    (hCross : K.adjoint.comp J = s • ContinuousLinearMap.id ℝ E)
    (hs : s^2≤1) :
    (stdGaussian A).map (fun z => (residualRead J K s z,J.adjoint z)) =
      ((stdGaussian E).map (fun z => Real.sqrt (1-s^2) • z)).prod (stdGaussian E) := by
  let f := residualRead J K s
  have hEq : f = -(K.adjoint.comp (remainder J)) := by
    ext1 z
    unfold f residualRead remainder
    simp only [sub_apply,smul_apply,neg_apply,comp_apply,id_apply,map_sub]
    have hx := DFunLike.congr_fun hCross (J.adjoint z)
    change K.adjoint (J (J.adjoint z)) = s • J.adjoint z at hx
    rw [hx]
    abel
  have hi := (projection_indep_remainder J hJ).symm.comp
    (show Measurable (-(K.adjoint) : A→L[ℝ] E) from (-(K.adjoint)).continuous.measurable)
    measurable_id
  have hInd : IndepFun f J.adjoint (stdGaussian A) := by
    rw [hEq]
    exact hi
  rw [hInd.map_prod_eq_prod_map_map f.continuous.aemeasurable J.adjoint.continuous.aemeasurable,
    projection_stdGaussian J hJ]
  suffices e : (stdGaussian A).map f =
      (stdGaussian E).map (fun z => Real.sqrt (1-s^2) • z) by rw [e]
  have hf' (x : E) : f.adjoint x = s • J x-K x := by
    apply ext_inner_left ℝ
    intro y
    rw [f.adjoint_inner_right,inner_sub_right,inner_smul_right]
    unfold f residualRead
    rw [sub_apply,smul_apply,inner_sub_left,inner_smul_left,RCLike.conj_to_real,
      J.adjoint_inner_left,K.adjoint_inner_left]
  have hsq (x : E) : ‖f.adjoint x‖^2 = (1-s^2)*‖x‖^2 := by
    have h1 : J.adjoint (J x) = x := DFunLike.congr_fun hJ x
    have h2 : K.adjoint (K x) = x := DFunLike.congr_fun hK x
    have hJK : K.adjoint (J x) = s • x := DFunLike.congr_fun hCross x
    have hnJ : ‖J x‖^2 = ‖x‖^2 := by
      rw [← real_inner_self_eq_norm_sq,← J.adjoint_inner_right,h1,real_inner_self_eq_norm_sq]
    have hnK : ‖K x‖^2 = ‖x‖^2 := by
      rw [← real_inner_self_eq_norm_sq,← K.adjoint_inner_right,h2,real_inner_self_eq_norm_sq]
    have hCr : ⟪J x,K x⟫ = s*‖x‖^2 := by
      rw [real_inner_comm,← K.adjoint_inner_right,hJK,inner_smul_right,real_inner_self_eq_norm_sq]
    rw [hf',norm_sub_sq_real,inner_smul_left,RCLike.conj_to_real,hCr,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hnJ,hnK]
    ring
  apply Measure.ext_of_charFun
  funext x
  rw [(rank_one_atom% char_linear),charFun_stdGaussian,charFun_map_smul,charFun_stdGaussian,
    ← Complex.ofReal_pow,← Complex.ofReal_pow,hsq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    Real.sq_sqrt (sub_nonneg.mpr hs)]


set_option maxHeartbeats 700000 in
theorem treeRead_reference (π : Measure E) [IsProbabilityMeasure π]
    (J K : E →L[ℝ] A) {c s : ℝ} (hc : 0≤c) (hc' : c^2≤1) (hs : s^2≤1)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ E)
    (hK : K.adjoint.comp K = ContinuousLinearMap.id ℝ E)
    (hCross : K.adjoint.comp J = s • ContinuousLinearMap.id ℝ E) :
    ((heatLaw π (1-c^2)).prod (stdGaussian A)).map (treeRead J K c s) =
      (heatLaw π (1-(c*s)^2)).prod (stdGaussian E) := by
  let μ := heatLaw π (1-c^2)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_heatLaw π _
  let D := residualRead J K s
  let a := fun z : A => (D z,J.adjoint z)
  let f := fun z : E×E => z.1+c • z.2
  let R := Real.sqrt (1-s^2)
  have ha : Measurable a := D.continuous.measurable.prodMk J.adjoint.continuous.measurable
  have hf : Measurable f := by unfold f; fun_prop
  have hA : (stdGaussian A).map a =
      ((stdGaussian E).map (fun z => R • z)).prod (stdGaussian E) :=
    gaussian_projection_pair J K hJ hK hCross hs
  have hAssoc : (((μ.prod ((stdGaussian E).map (fun z => R • z))).prod (stdGaussian E)).map
      (MeasurableEquiv.prodAssoc : (E×E)×E ≃ᵐ E×(E×E))) =
        μ.prod (((stdGaussian E).map (fun z => R • z)).prod (stdGaussian E)) :=
    Measure.prodAssoc_prod
  have hL : (μ.prod ((stdGaussian E).map (fun z => R • z))).map f =
      heatLaw μ (c^2*(1-s^2)) := by
    rw [← Measure.map_id (μ:=μ),Measure.map_prod_map _ _ measurable_id (by fun_prop),
      Measure.map_map hf (measurable_id.prodMap (by fun_prop))]
    simp only [Measure.map_id]
    unfold heatLaw
    congr 1
    funext z
    change z.1+c • (R • z.2) = z.1+Real.sqrt (c^2*(1-s^2)) • z.2
    rw [smul_smul,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]
  have hQ : (μ.prod (stdGaussian A)).map (Prod.map id a) =
      μ.prod (((stdGaussian E).map (fun z => R • z)).prod (stdGaussian E)) := by
    rw [← Measure.map_prod_map _ _ measurable_id ha,Measure.map_id,hA]
  have hS : (μ.prod (stdGaussian A)).map (treeRead J K c s) =
      ((μ.prod (((stdGaussian E).map (fun z => R • z)).prod (stdGaussian E))).map
        (fun z : E×(E×E) => (f (z.1,z.2.1),z.2.2))) := by
    rw [← hQ,Measure.map_map (by unfold f; fun_prop) (measurable_id.prodMap ha)]
    rfl
  change (μ.prod (stdGaussian A)).map _ = _
  rw [hS,← hAssoc,Measure.map_map (by unfold f; fun_prop) MeasurableEquiv.prodAssoc.measurable]
  change (((μ.prod ((stdGaussian E).map (fun z => R • z))).prod (stdGaussian E)).map
    (Prod.map f id)) = _
  rw [← Measure.map_prod_map _ _ hf measurable_id,Measure.map_id,hL]
  unfold μ
  rw [heatLaw_add π (sub_nonneg.mpr hc') (by positivity)]
  congr 2
  ring

/-- The exact reduction from lifted relative entropy to the physical
pre-noise A_s. The lift is supplied separately: no assertion about the
sum of local visit defects appears in this data-processing step. -/
theorem preNoise_le_lift_entropy (π : Measure E) [IsProbabilityMeasure π]
    (β : Measure (E×A)) [IsProbabilityMeasure β] (J K : E →L[ℝ] A)
    {c s : ℝ} (hc : 0≤c) (hc' : c^2≤1) (hs : s^2≤1)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ E)
    (hK : K.adjoint.comp K = ContinuousLinearMap.id ℝ E)
    (hCross : K.adjoint.comp J = s • ContinuousLinearMap.id ℝ E) :
    klDiv (β.map (treeRead J K c s)) ((heatLaw π (1-(c*s)^2)).prod (stdGaussian E)) ≤
      klDiv β ((heatLaw π (1-c^2)).prod (stdGaussian A)) := by
  let : IsProbabilityMeasure (heatLaw π (1-c^2)) := isProbabilityMeasure_heatLaw π _
  rw [← treeRead_reference π J K hc hc' hs hJ hK hCross]
  exact klDiv_map_le _ _ (treeRead_measurable J K c s)

end
end ColdStartV13.FullTreeEntropyProjection

