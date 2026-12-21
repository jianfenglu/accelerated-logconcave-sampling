
import ColdStartV13.VisitFullArraySpareDerivative
import ColdStartV13.ActualWarmHistory
import ColdStartV13.ApproxLMCTransfer
import Mathlib.Probability.Kernel.Disintegration.Unique

/-! Bayes disintegration on the actual rank-one retained array. The
canonical substitute is the same raw tilt of the original momentum
prior as in the full-array spare derivative; no RCD agreement assumed. -/
namespace ColdStartV13.VisitRetainedArrayBayes
open MeasureTheory ProbabilityTheory Filter Real InnerProductSpace
open ColdStartV13.VisitRankOneGaussian ColdStartV13.ApproxLMCTransfer
open ColdStartV13.ActualWarmHistory ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.VisitFullArraySpareDerivative
open ColdStartV13.Reuse.Samplinglib.RadonNikodym
open ColdStartV13.GaussianSobolev (V)
open scoped ENNReal InnerProduct
noncomputable section
variable {I : Type*} [Fintype I]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I
local notation "γ" => (stdGaussian X)
local notation "Γ" => (stdGaussian Y)

def sourceRetainedJoint (μ : Measure X) (J : X→L[ℝ]Y) (b : ℝ) : Measure (Y×X) :=
  ((μ.prod γ).prod Γ).map (fun z : (X×X)×Y =>
    (replaceProjection J (b • z.1.1+√(1-b^2) • z.1.2) z.2,z.1.1))

instance sourceRetainedJoint_probability (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) (b : ℝ) : IsProbabilityMeasure (sourceRetainedJoint μ J b) := by
  unfold sourceRetainedJoint
  exact (Measure.isProbabilityMeasure_map_iff (by unfold replaceProjection; fun_prop)).mpr inferInstance

def posteriorReadKernel (μ : Measure X) [SFinite μ] (J : X→L[ℝ]Y) (b : ℝ) : Kernel Y X :=
  (Kernel.const Y μ).withDensity (fun A P =>
    ENNReal.ofReal (exp (exponent b (J.adjoint A) P)/relativePartition μ b (J.adjoint A)))

theorem relativePartition_measurable (μ : Measure X) [SFinite μ] (b : ℝ) :
    Measurable (relativePartition μ b) := by
  have h : Measurable (fun z : X×X => exp (exponent b z.1 z.2)) := by unfold exponent; fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

omit [FiniteDimensional ℝ Y] in
theorem posteriorReadKernel_apply (μ : Measure X) [SFinite μ] (J : X→L[ℝ]Y) (b : ℝ) (A : Y) :
    posteriorReadKernel μ J b A = retainedPrior μ b (J.adjoint A) := by
  have hZ := (relativePartition_measurable μ b).comp J.adjoint.continuous.measurable
  have hd : Measurable (Function.uncurry (fun (A : Y) (P : X) =>
      ENNReal.ofReal (exp (exponent b (J.adjoint A) P)/relativePartition μ b (J.adjoint A)))) := by
    have he : Measurable (fun p : Y×X => exp (exponent b (J.adjoint p.1) p.2)) := by
      unfold exponent
      fun_prop
    exact (he.div (hZ.comp measurable_fst)).ennreal_ofReal
  rw [posteriorReadKernel, Kernel.withDensity_apply _ hd,Kernel.const_apply,retainedPrior]
  rfl

omit [FiniteDimensional ℝ Y] in
theorem posteriorReadKernel_markov (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) {b : ℝ} (hb : b^2<1) : IsMarkovKernel (posteriorReadKernel μ J b) := by
  constructor
  intro A
  rw [posteriorReadKernel_apply,retainedPrior]
  exact isProbabilityMeasure_tilted (integrable_relative_weight μ hb (J.adjoint A))

set_option maxHeartbeats 1250000 in
theorem source_retained_joint_density (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {b : ℝ} (hb : b^2<1) :
    sourceRetainedJoint μ J b = ((Γ).prod μ).withDensity (fun z =>
      ENNReal.ofReal (relativeFactor X b * exp (exponent b (J.adjoint z.1) z.2))) := by
  let P : Kernel X X := Kernel.deterministic id measurable_id
  let a := fun x : X => b • x
  let ν := μ ⊗ₘ retainedKernel P (fun _ => b)
  let S : X×Y ≃ᵐ Y×X := MeasurableEquiv.prodComm
  let R := fun z : (X×X)×Y => (z.1.1,replaceProjection J z.1.2 z.2)
  have hR : Measurable R := by unfold R replaceProjection; fun_prop
  have hA : Measurable a := by unfold a; fun_prop
  have hStep : retainedKernel P (fun _ => b) = gaussianStep a (1-b^2) := by
    ext1 x
    rw [retainedKernel_apply P measurable_const x hb,gaussianStep_apply a hA]
    have hP : P x = Measure.dirac x := by simp [P,Kernel.deterministic_apply]
    rw [hP, retainedLaw, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hν : ν = ((μ.prod γ)).map (fun q : X×X => (q.1,b • q.1+√(1-b^2) • q.2)) := by
    change μ ⊗ₘ retainedKernel P (fun _ => b) = gaussianJoint μ a (1-b^2)
    rw [hStep,gaussianJoint_eq_compProd μ a hA]
  have hLaw : sourceRetainedJoint μ J b = ((ν.prod Γ).map R).map S := by
    have hf : Measurable (fun q : X×X => (q.1,b • q.1+√(1-b^2) • q.2)) := by fun_prop
    have hprod : ((μ.prod γ).map (fun q : X×X => (q.1,b • q.1+√(1-b^2) • q.2))).prod Γ =
        ((μ.prod γ).prod Γ).map (Prod.map (fun q : X×X => (q.1,b • q.1+√(1-b^2) • q.2)) id) := by
      simpa only [Measure.map_id] using Measure.map_prod_map (μ.prod γ) Γ hf measurable_id
    rw [hν,hprod,Measure.map_map S.measurable hR,
      Measure.map_map (S.measurable.comp hR) (hf.prodMap measurable_id)]
    rfl
  rw [hLaw]
  have hbM : Measurable (fun _ : X => b) := measurable_const
  have hW := retained_array_true_likelihood μ P hbM (fun _ => hb) J hJ
  change (ν.prod Γ).map R =
    (μ.prod Γ).withDensity (fun u : X×Y => ENNReal.ofReal (exp (ell (P u.1) b (J.adjoint u.2)))) at hW
  rw [hW]
  have hM : Measurable (fun u : X×Y => ENNReal.ofReal (exp (ell (P u.1) b (J.adjoint u.2)))) :=
    ((ColdStartV13.ParametricRetainedLikelihood.parametric_ell_measurable P hbM).comp
      (measurable_fst.prodMk (J.adjoint.continuous.measurable.comp measurable_snd))).exp.ennreal_ofReal
  rw [measurableEquiv_map_withDensity S _ hM]
  change ((μ.prod Γ).map Prod.swap).withDensity _ = _
  rw [Measure.prod_swap]
  congr 1
  funext z
  change ENNReal.ofReal (exp (ell (P z.2) b (J.adjoint z.1))) =
    ENNReal.ofReal (relativeFactor X b*exp (exponent b (J.adjoint z.1) z.2))
  have hP : P z.2 = Measure.dirac z.2 := by simp [P,Kernel.deterministic_apply]
  rw [hP, exp_ell_eq_relativePartition _ hb, relativePartition]
  rw [integral_dirac]

set_option maxHeartbeats 1200000 in
theorem source_retained_joint_disintegrates (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {b : ℝ} (hb : b^2<1) :
    sourceRetainedJoint μ J b = (sourceRetainedJoint μ J b).fst ⊗ₘ posteriorReadKernel μ J b := by
  let K := posteriorReadKernel μ J b
  let ζ := fun A : Y => ENNReal.ofReal (relativeFactor X b*relativePartition μ b (J.adjoint A))
  let : IsMarkovKernel K := posteriorReadKernel_markov μ J hb
  have hZ := (relativePartition_measurable μ b).comp J.adjoint.continuous.measurable
  have hζ : Measurable ζ := (hZ.const_mul _).ennreal_ofReal
  have hFact : sourceRetainedJoint μ J b = ((Γ).withDensity ζ) ⊗ₘ K := by
    rw [source_retained_joint_density μ J hJ hb]
    let f := fun (A : Y) (P : X) =>
      ENNReal.ofReal (exp (exponent b (J.adjoint A) P)/relativePartition μ b (J.adjoint A))
    have hf : Measurable (Function.uncurry f) := by
      have he : Measurable (fun p : Y×X => exp (exponent b (J.adjoint p.1) p.2)) := by
        unfold exponent
        fun_prop
      exact (he.div (hZ.comp measurable_fst)).ennreal_ofReal
    change _ = ((Γ).withDensity ζ) ⊗ₘ (Kernel.const Y μ).withDensity f
    let : IsMarkovKernel ((Kernel.const Y μ).withDensity f) := inferInstanceAs (IsMarkovKernel K)
    rw [Measure.withDensity_compProd_withDensity (κ:=Kernel.const Y μ) hζ hf,Measure.compProd_const]
    congr 1
    funext z
    have hNz : 0<relativePartition μ b (J.adjoint z.1) := integral_exp_pos (integrable_relative_weight μ hb _)
    have hF : 0<relativeFactor X b := relativeFactor_pos hb
    change ENNReal.ofReal (relativeFactor X b*exp (exponent b (J.adjoint z.1) z.2)) =
      ENNReal.ofReal (relativeFactor X b*relativePartition μ b (J.adjoint z.1)) *
        ENNReal.ofReal (exp (exponent b (J.adjoint z.1) z.2)/relativePartition μ b (J.adjoint z.1))
    rw [← ENNReal.ofReal_mul (mul_nonneg hF.le hNz.le)]
    congr 1
    field_simp [hNz.ne']
  have hMarg := congrArg Measure.fst hFact
  rw [Measure.fst_compProd] at hMarg
  rw [hMarg]
  exact hFact

theorem source_retained_condKernel_eq_Bayes (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {b : ℝ} (hb : b^2<1) :
    ∀ᵐ A ∂(sourceRetainedJoint μ J b).fst,
      (sourceRetainedJoint μ J b).condKernel A = retainedPrior μ b (J.adjoint A) := by
  let ρ := sourceRetainedJoint μ J b
  let K := posteriorReadKernel μ J b
  let : IsMarkovKernel K := posteriorReadKernel_markov μ J hb
  have hD : ρ = ρ.fst ⊗ₘ K := source_retained_joint_disintegrates μ J hJ hb
  exact (eq_condKernel_of_measure_eq_compProd K hD).mono fun A h =>
    h.symm.trans (posteriorReadKernel_apply μ J b A)

end
end ColdStartV13.VisitRetainedArrayBayes
