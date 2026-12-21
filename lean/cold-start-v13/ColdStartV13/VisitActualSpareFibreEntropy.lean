import ColdStartV13.VisitRetainedArrayBayes
import ColdStartV13.VisitPhysicalSourceKernels
import ColdStartV13.VisitSpareMehlerProjection
import ColdStartV13.ConditionalQuantileLift
import ColdStartV13.Reuse.TauCeti.ConditionalKL

/-! Actual standardized spare fibre KL for a fixed input position. Both
conditionals and their base retained law come from the same Gaussian
replacement array used in the manuscript. -/
namespace ColdStartV13.VisitActualSpareFibreEntropy
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Set Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitSpareMehlerProjection
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSpareReadNormalization
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitSourceSpareFibreLaw
open ColdStartV13.VisitParametricRetainedMap ColdStartV13.ConditionalQuantileLift
open ColdStartV13.TauCetiPort
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {I Y : Type*} [Fintype I]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I
local notation "γ" => (stdGaussian X)
local notation "Γ" => (stdGaussian Y)

def standardizedRead (J : X →L[ℝ] Y) (b : ℝ) (z : Y×X) : Y×X :=
  (z.1,retainedResidual (b^2) (b • J.adjoint z.1) z.2)

def standardizedBayes (μ : Measure X) [SFinite μ] (J : X →L[ℝ] Y) (b : ℝ) : Kernel Y X :=
  sourceSparePrior (posteriorReadKernel μ J b) (fun _ => b^2) (fun y => b • J.adjoint y)

def directStandardizedJoint (μ : Measure X) (J : X →L[ℝ] Y) (b : ℝ) : Measure (Y×X) :=
  (sourceRetainedJoint μ J b).map (standardizedRead J b)

omit [FiniteDimensional ℝ Y] in
theorem standardizedBayes_markov (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X →L[ℝ] Y) {b : ℝ} (hb : b^2<1) : IsMarkovKernel (standardizedBayes μ J b) := by
  let : IsMarkovKernel (posteriorReadKernel μ J b) := posteriorReadKernel_markov μ J hb
  exact sourceSparePrior_markov (posteriorReadKernel μ J b) measurable_const (by fun_prop)

private theorem standardizedBayes_disintegrates (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X →L[ℝ] Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {b : ℝ} (hb : b^2<1) :
    directStandardizedJoint μ J b = (sourceRetainedJoint μ J b).fst ⊗ₘ standardizedBayes μ J b := by
  let ρ := sourceRetainedJoint μ J b
  let K := posteriorReadKernel μ J b
  let V := standardizedBayes μ J b
  let : IsMarkovKernel K := posteriorReadKernel_markov μ J hb
  let : IsMarkovKernel V := standardizedBayes_markov μ J hb
  let F := fun z : Y×X => retainedResidual (b^2) (b • J.adjoint z.1) z.2
  have hF : Measurable F := by unfold F retainedResidual; fun_prop
  change ρ.map (fun z => (z.1,F z)) = ρ.fst ⊗ₘ V
  have hρ : ρ=ρ.fst ⊗ₘ K := source_retained_joint_disintegrates μ J hJ hb
  nth_rw 1 [hρ]
  exact map_compProd_by_fiber measurable_id hF (Measure.map_id (μ:=ρ.fst))
    (fun A => (retainingMap_apply K hF A).symm)

set_option maxHeartbeats 300000 in
private theorem standardized_reference_factorizes (J : X →L[ℝ] Y)
    (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X) {b : ℝ} (hb : b^2<1) :
    directStandardizedJoint γ J b = (sourceRetainedJoint γ J b).fst.prod γ := by
  let s := Real.sqrt (1-b^2)
  let R := readReflection (I:=I) b s
  let F := fun z : X×Y => replaceProjection J z.1 z.2
  let F' := fun z : (X×X)×Y => (replaceProjection J z.1.1 z.2,z.1.2)
  have hF : Measurable F := by unfold F replaceProjection; fun_prop
  have hF' : Measurable F' := by unfold F' replaceProjection; fun_prop
  have hs : 0<s := Real.sqrt_pos.mpr (sub_pos.mpr hb)
  have hs2 : s^2=1-b^2 := Real.sq_sqrt (sub_pos.mpr hb).le
  have hUnit : b^2+s^2=1 := by rw [hs2]; ring
  have hR : Measurable R := by unfold R readReflection; fun_prop
  have hAlgebra (P G : X) :
      retainedResidual (b^2) (b • (b • P+s • G)) P = s • P-b • G := by
    have hZ : (1-b^2:ℝ)=s*s := by rw [← pow_two,hs2]
    unfold retainedResidual
    change s⁻¹ • (P-b • (b • P+s • G)) = _
    have hAP : P-b • (b • P+s • G) = ((1:ℝ)-b*b) • P-(b*s) • G := by
      rw [smul_add,smul_smul,smul_smul,←sub_sub]
      nth_rw 1 [← one_smul ℝ P]
      rw [←sub_smul]
    rw [hAP,show (1:ℝ)-b*b=s*s by nlinarith only [hZ],smul_sub,smul_smul,smul_smul]
    congr 1 <;> field_simp [hs.ne']
  have hEq : directStandardizedJoint γ J b =
      (((γ).prod γ).prod Γ).map (F' ∘ Prod.map R id) := by
    unfold directStandardizedJoint sourceRetainedJoint
    rw [Measure.map_map (by unfold standardizedRead retainedResidual; fun_prop)
      (by unfold replaceProjection; fun_prop)]
    congr 1
    funext z
    change (replaceProjection J (b • z.1.1+s • z.1.2) z.2,
      retainedResidual (b^2) (b • J.adjoint
        (replaceProjection J (b • z.1.1+s • z.1.2) z.2)) z.1.1) = _
    rw [read_replacement J hJ,hAlgebra]
    rfl
  have hL : directStandardizedJoint γ J b = (((γ).prod Γ).map F).prod γ := by
    rw [hEq,← Measure.map_map hF' (hR.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hR measurable_id,Measure.map_id,
      readReflection_standard b s hUnit]
    let T := fun z : (X×X)×Y => ((z.1.1,z.2),z.1.2)
    have hT : Measurable T := by unfold T; fun_prop
    have hMap : (((γ).prod γ).prod Γ).map T = ((γ).prod Γ).prod γ := by
      let P : (X×X)×Y ≃ᵐ X×(X×Y) := MeasurableEquiv.prodAssoc
      let Q : X×(X×Y) ≃ᵐ X×(Y×X) := (MeasurableEquiv.refl X).prodCongr MeasurableEquiv.prodComm
      let U : X×(Y×X) ≃ᵐ (X×Y)×X := MeasurableEquiv.prodAssoc.symm
      have hE : T = (U ∘ Q) ∘ P := rfl
      rw [hE,←Measure.map_map (U.measurable.comp Q.measurable) P.measurable]
      have hP : (((γ).prod γ).prod Γ).map P = (γ).prod ((γ).prod Γ) :=
        (measurePreserving_prodAssoc γ γ Γ).map_eq
      rw [hP,←Measure.map_map U.measurable Q.measurable]
      change (((γ).prod ((γ).prod Γ)).map (Prod.map id Prod.swap)).map U = _
      rw [←Measure.map_prod_map _ _ measurable_id measurable_swap,Measure.map_id,Measure.prod_swap]
      exact (measurePreserving_prodAssoc γ Γ γ).symm.map_eq
    change (((γ).prod γ).prod Γ).map (Prod.map F id ∘ T) = _
    rw [←Measure.map_map (hF.prodMap measurable_id) hT,hMap,
      ←Measure.map_prod_map _ _ hF measurable_id,Measure.map_id]
  have hρ := congrArg Measure.fst hL
  have hFst : (directStandardizedJoint γ J b).fst = (sourceRetainedJoint γ J b).fst := by
    unfold directStandardizedJoint Measure.fst
    rw [Measure.map_map measurable_fst (by unfold standardizedRead retainedResidual; fun_prop)]
    rfl
  rw [hFst] at hρ
  change (sourceRetainedJoint γ J b).fst = (((γ).prod Γ).map F |>.prod γ).map Prod.fst at hρ
  rw [Measure.map_fst_prod,measure_univ,one_smul] at hρ
  rwa [← hρ] at hL

/-- For the actual retained law, the conditional normalized momentum
priors have mean relative entropy at most the original input KL.
Consequently the physical spare interval's finite-KL premise holds
almost everywhere under the actual law, not just the reference. -/
theorem actual_retained_conditional_entropy (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X →L[ℝ] Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {b : ℝ} (hb : b^2<1) :
    let ρ := (sourceRetainedJoint μ J b).fst
    let K := standardizedBayes μ J b
    (∫⁻ A, klDiv (K A) γ ∂ρ) ≤ klDiv μ γ ∧
    (klDiv μ γ ≠ ∞ → ∀ᵐ A ∂ρ, klDiv (K A) γ ≠ ∞) := by
  intro ρ K
  let ρ₀ := (sourceRetainedJoint γ J b).fst
  let : IsMarkovKernel K := standardizedBayes_markov μ J hb
  let : IsProbabilityMeasure ρ := inferInstance
  let : IsProbabilityMeasure ρ₀ := inferInstance
  have hC : klDiv (directStandardizedJoint μ J b) (directStandardizedJoint γ J b) ≤
      klDiv μ γ := by
    let f := fun z : (X×X)×Y =>
      (replaceProjection J (b • z.1.1+√(1-b^2) • z.1.2) z.2,z.1.1)
    have hf : Measurable f := by unfold f replaceProjection; fun_prop
    have hT : Measurable (standardizedRead J b) := by
      unfold standardizedRead retainedResidual; fun_prop
    unfold directStandardizedJoint sourceRetainedJoint
    rw [Measure.map_map hT hf,Measure.map_map hT hf]
    refine (klDiv_map_le _ _ (hT.comp hf)).trans ?_
    simp only [←Measure.compProd_const,klDiv_compProd_left,le_refl]
  have hD := klDiv_compProd_eq_add_lintegral (κ:=K) (η:=Kernel.const Y γ) (μ:=ρ) (ν:=ρ₀)
  rw [← standardizedBayes_disintegrates μ J hJ hb,
    Measure.compProd_const,← standardized_reference_factorizes J hJ hb] at hD
  simp only [Kernel.const_apply] at hD
  rw [hD] at hC
  have hE := (le_self_add (a:=∫⁻ A, klDiv (K A) γ ∂ρ) (b:=klDiv ρ ρ₀))
  have hLe : (∫⁻ A, klDiv (K A) γ ∂ρ) ≤ klDiv μ γ := by
    rw [add_comm] at hE
    exact hE.trans hC
  refine ⟨hLe,fun hf => ?_⟩
  have hM : Measurable (fun A => klDiv (K A) γ) := by
    simpa only [Kernel.const_apply] using
      (Kernel.measurable_klDiv K (Kernel.const Y γ))
  exact (ae_lt_top hM (hLe.trans_lt hf.lt_top).ne).mono (fun _ h => h.ne)

end
end ColdStartV13.VisitActualSpareFibreEntropy

open ColdStartV13.VisitActualSpareFibreEntropy
