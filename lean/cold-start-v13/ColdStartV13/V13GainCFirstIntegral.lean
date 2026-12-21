import ColdStartV13.V13GainCFirstCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# First spatial split through the exact Bochner path integral

The same signed coefficient field supplies its differentiable
integral. We test a fixed external Hilbert split before taking
the integral, so the aggregation never pays a coordinate count.
-/
namespace ColdStartV13.V13GainCFirstIntegral

open Finset MeasureTheory Filter Set ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.V13GainCFirstTensor ColdStartV13.V13GainCFirstCalculus
open scoped Topology

noncomputable section

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]

abbrev Jacobian (I : Type*) [Fintype I] := V I→L[ℝ]Endo I

private local instance : NormedAddCommGroup (Endo I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Endo I) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (Jacobian I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Jacobian I) := ContinuousLinearMap.toNormedSpace

private def evalCoeff (i j k : I) : Jacobian I→L[ℝ]ℝ :=
  (PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i).comp
    ((ContinuousLinearMap.apply ℝ (V I) (basisDir j)).comp
      (ContinuousLinearMap.apply ℝ (Endo I) (basisDir k)))

private def outTest (u : I→ℝ) (v : I×I→ℝ) : Jacobian I→L[ℝ]ℝ :=
  ∑ i,∑ q : I×I,(u i*v q) • evalCoeff i q.2 q.1

private def inTest (u : I→ℝ) (v : I×I→ℝ) : Jacobian I→L[ℝ]ℝ :=
  ∑ i,∑ q : I×I,(u i*v q) • evalCoeff q.2 i q.1

private theorem outTest_apply (u : I→ℝ) (v : I×I→ℝ) (J : Jacobian I) :
    outTest u v J=∑ i,u i*action (outputSplit (jacobianCoeff J)) v i := by
  unfold outTest
  simp only [_root_.sum_apply,smul_apply,smul_eq_mul,outputSplit,jacobianCoeff,
    evalCoeff,comp_apply,ContinuousLinearMap.apply_apply,PiLp.proj_apply,action,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro q _
  ring

private theorem inTest_apply (u : I→ℝ) (v : I×I→ℝ) (J : Jacobian I) :
    inTest u v J=∑ i,u i*action (inputSplit (jacobianCoeff J)) v i := by
  unfold inTest
  simp only [_root_.sum_apply,smul_apply,smul_eq_mul,inputSplit,jacobianCoeff,
    evalCoeff,comp_apply,ContinuousLinearMap.apply_apply,PiLp.proj_apply,action,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro q _
  ring

theorem twoCuts_integral {μ : Measure Ω} (J : Ω→Jacobian I) (hJ : Integrable J μ)
    (w : Ω→ℝ) (hw : Integrable w μ)
    (h : ∀ᵐ s ∂μ, twoCuts (jacobianCoeff (J s)) (w s)) :
    twoCuts (jacobianCoeff (∫ s,J s ∂μ)) (∫ s,w s ∂μ) := by
  constructor
  · intro u v
    rw [← outTest_apply, ← (outTest u v).integral_comp_comm hJ]
    calc
      _ ≤ ∫ s, |outTest u v (J s)| ∂μ :=
        norm_integral_le_integral_norm (f:=fun s=>outTest u v (J s))
      _ ≤ ∫ s,w s*Real.sqrt (energy u)*Real.sqrt (energy v) ∂μ :=
        integral_mono_ae ((outTest u v).integrable_comp hJ).abs
          ((hw.mul_const _).mul_const _) (h.mono fun s hs=>by
            change |outTest u v (J s)|≤w s*Real.sqrt (energy u)*Real.sqrt (energy v)
            rw [outTest_apply]
            exact hs.1 u v)
      _ = _ := by rw [integral_mul_const,integral_mul_const]
  · intro u v
    rw [← inTest_apply, ← (inTest u v).integral_comp_comm hJ]
    calc
      _ ≤ ∫ s, |inTest u v (J s)| ∂μ :=
        norm_integral_le_integral_norm (f:=fun s=>inTest u v (J s))
      _ ≤ ∫ s,w s*Real.sqrt (energy u)*Real.sqrt (energy v) ∂μ :=
        integral_mono_ae ((inTest u v).integrable_comp hJ).abs
          ((hw.mul_const _).mul_const _) (h.mono fun s hs=>by
            change |inTest u v (J s)|≤w s*Real.sqrt (energy u)*Real.sqrt (energy v)
            rw [inTest_apply]
            exact hs.2 u v)
      _ = _ := by rw [integral_mul_const,integral_mul_const]

/-- Differentiate the actual signed coefficient integral under an
integrable local envelope and bound its two true tensor cuts. -/
theorem firstCuts_integral {μ : Measure Ω}
    (F : V I→Ω→Endo I) (F' : V I→Ω→Jacobian I) (x : V I) (ρ : ℝ)
    {s : Set (V I)} (hs : s∈𝓝 x)
    (hM : ∀ᶠ y in 𝓝 x,AEStronglyMeasurable (F y) μ) (hI : Integrable (F x) μ)
    (hD : AEStronglyMeasurable (F' x) μ) (bound : Ω→ℝ) (hbound : Integrable bound μ)
    (hDom : ∀ᵐ t ∂μ,∀ y∈s,‖F' y t‖≤bound t)
    (hDer : ∀ᵐ t ∂μ,∀ y∈s,HasFDerivAt (fun z=>F z t) (F' y t) y)
    (w : Ω→ℝ) (hw : Integrable w μ)
    (hCuts : ∀ᵐ t ∂μ,twoCuts (jacobianCoeff (ρ • F' x t)) (w t)) :
    firstCuts ρ (fun y=>∫ t,F y t ∂μ) x (∫ t,w t ∂μ) := by
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hM hI hD hDom hbound hDer
  have hInt : Integrable (F' x) μ :=
    hbound.mono' hD (hDom.mono fun _ ht=>ht x (mem_of_mem_nhds hs))
  rw [firstCuts,h.fderiv,← integral_smul]
  exact twoCuts_integral _ (hInt.smul ρ) w hw hCuts

omit [DecidableEq I] in
/-- Differentiability companion for using the exact integral in a
larger chain of pointwise operator compositions. -/
theorem differentiableAt_path_integral {μ : Measure Ω}
    (F : V I→Ω→Endo I) (F' : V I→Ω→Jacobian I) (x : V I)
    {s : Set (V I)} (hs : s∈𝓝 x)
    (hM : ∀ᶠ y in 𝓝 x,AEStronglyMeasurable (F y) μ) (hI : Integrable (F x) μ)
    (hD : AEStronglyMeasurable (F' x) μ) (bound : Ω→ℝ) (hbound : Integrable bound μ)
    (hDom : ∀ᵐ t ∂μ,∀ y∈s,‖F' y t‖≤bound t)
    (hDer : ∀ᵐ t ∂μ,∀ y∈s,HasFDerivAt (fun z=>F z t) (F' y t) y) :
    DifferentiableAt ℝ (fun y=>∫ t,F y t ∂μ) x :=
  (hasFDerivAt_integral_of_dominated_of_fderiv_le hs hM hI hD hDom hbound hDer).differentiableAt

end
end ColdStartV13.V13GainCFirstIntegral
