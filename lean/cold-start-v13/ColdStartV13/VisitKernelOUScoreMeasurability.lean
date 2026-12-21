import ColdStartV13.OUIntegratedMark
import ColdStartV13.GaussianHilbertSchmidt
import ColdStartV13.OUGradientBudget
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Measurability of the actual OU posterior mark and its derivatives with
arbitrary retained measurable data. The retained variable need not have a
topology; this removes a source measurability premise from the shifted
OU derivative budget. -/
namespace ColdStartV13.VisitKernelOUScoreMeasurability
open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.OUIntegratedMark ColdStartV13.OUJointMark ColdStartV13.GaussianConvolution
open private clock_pos timeStep_to_zero from ColdStartV13.OUIntegratedMark
open scoped Topology ENNReal
noncomputable section

variable {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

local notation "S" => (ℝ × A) × E

omit [FiniteDimensional ℝ F] in
theorem kernel_ouMark_measurable (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A × E → F) (hf : StronglyMeasurable f) :
    Measurable (fun z : S => ouMark (κ z.1.2) (fun y => f (z.1.2,y)) z.1.1 z.2) := by
  let K : Kernel S E := κ.comap (fun z : S => z.1.2) (measurable_snd.comp measurable_fst)
  let W := fun q : S × E => Real.exp
    (-‖q.2-Real.exp q.1.1.1 • q.1.2‖^2/(2*(√(clock q.1.1.1))^2))
  have hW : Measurable W := by unfold W clock; fun_prop
  have hF : StronglyMeasurable (fun q : S × E => f (q.1.1.2,q.2)) :=
    hf.comp_measurable (((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk measurable_snd)
  have hn : Measurable (fun z : S => ∫ y, W (z,y) • f (z.1.2,y) ∂K z) :=
    (hW.stronglyMeasurable.smul hF).integral_kernel_prod_right'.measurable
  have hd : Measurable (fun z : S => ∫ y, W (z,y) ∂K z) :=
    hW.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have he (z : S) : ouMark (κ z.1.2) (fun y => f (z.1.2,y)) z.1.1 z.2 =
      (∫ y, W (z,y) ∂K z)⁻¹ • (∫ y, W (z,y) • f (z.1.2,y) ∂K z) := by
    unfold ouMark heatMark posterior W K
    rw [integral_tilted,← integral_smul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp [div_eq_inv_mul, mul_comm, smul_smul]
  simp_rw [he]
  exact hd.inv.smul hn

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem ouMark_differentiable_all (ν : Measure E) [IsProbabilityMeasure ν]
    {f : E → F} (hf : Integrable f ν) (t : ℝ) (x : E) :
    DifferentiableAt ℝ (ouMark ν f t) x := by
  by_cases ht : 0<t
  · have hA : DifferentiableAt ℝ (fun y : E => (clock t,Real.exp t • y)) x :=
      (differentiableAt_const _).prodMk (differentiableAt_id.const_smul _)
    exact (heatMark_differentiableAt hf (clock_pos ht)).comp x hA
  · have hC : clock t ≤ 0 := by
      unfold clock
      have h := Real.exp_le_one_iff.mpr (show 2*t≤0 by linarith [le_of_not_gt ht])
      linarith
    have hZ : (ouMark ν f t) = fun _ => ∫ y, f y ∂ν.tilted (fun _ => (0:ℝ)) := by
      funext y
      simp [ouMark,heatMark,posterior,Real.sqrt_eq_zero_of_nonpos hC]
    rw [hZ]
    exact differentiableAt_const _

/-- Directional derivative measurability follows from the exact OU kernel
formula and ordinary difference quotients, including zero/negative times. -/
theorem kernel_ouMark_derivative_measurable (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A × E → F) (hf : StronglyMeasurable f)
    (hfibre : ∀ a, Integrable (fun y => f (a,y)) (κ a)) (u : E) :
    Measurable (fun z : S =>
      fderiv ℝ (ouMark (κ z.1.2) (fun y => f (z.1.2,y)) z.1.1) z.2 u) := by
  let H := fun z : S => ouMark (κ z.1.2) (fun y => f (z.1.2,y)) z.1.1 z.2
  have hH : Measurable H := kernel_ouMark_measurable κ f hf
  let step := fun n : ℕ => ((n:ℝ)+1)⁻¹
  let Q := fun (n : ℕ) (z : S) => (step n)⁻¹ • (H (z.1,z.2+step n • u)-H z)
  have hQ (n : ℕ) : Measurable (Q n) := by
    unfold Q
    exact ((hH.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hH).const_smul _
  refine measurable_of_tendsto_metrizable hQ (tendsto_pi_nhds.mpr fun z => ?_)
  have hStep : Tendsto step atTop (𝓝[≠] (0:ℝ)) :=
    timeStep_to_zero
  have hD := (ouMark_differentiable_all (κ z.1.2) (hfibre z.1.2) z.1.1 z.2).hasFDerivAt
  have hL := (hD.hasLineDerivAt (v:=u)).tendsto_slope_zero
  simpa only [Q,H,Function.comp_def] using hL.comp hStep

open ColdStartV13.GaussianHilbertSchmidt ColdStartV13.OUGradientBudget in
/-- The exact observed Hilbert--Schmidt OU energy is jointly measurable,
including when its retained conditional law varies arbitrarily. -/
theorem kernel_ouMark_hs_energy_measurable (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A × E → F) (hf : StronglyMeasurable f)
    (hfibre : ∀ a, Integrable (fun y => f (a,y)) (κ a)) :
    Measurable (fun q : (ℝ×A)×(E×E) =>
      ENNReal.ofReal (2*hsSq (fderiv ℝ (ouMark (κ q.1.2) (fun y => f (q.1.2,y)) q.1.1)
        (observedPair q.1.1 q.2)))) := by
  let O := fun q : (ℝ×A)×(E×E) => (q.1,observedPair q.1.1 q.2)
  have hO : Measurable O := by unfold O observedPair clock; fun_prop
  unfold hsSq
  refine (Measurable.const_mul (Finset.measurable_sum _ (fun i _ => ?_)) 2).ennreal_ofReal
  exact (((kernel_ouMark_derivative_measurable κ f hf hfibre
    ((stdOrthonormalBasis ℝ E) i)).comp hO).norm).pow_const 2

/-- Canonical representative on all fibres, with no effect on the genuine
source law. It only changes the null set where the given mark is not
integrable in the retained conditional distribution. -/
def integrableFibreMark (κ : Kernel A E) (f : A × E → F) (z : A × E) : F :=
  by
  classical
  exact if Integrable (fun y => f (z.1,y)) (κ z.1) then f z else 0

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem integrableFibreMark_spec (ν : Measure A) [IsProbabilityMeasure ν]
    (κ : Kernel A E) [IsMarkovKernel κ] (f : A × E → F)
    (hf : StronglyMeasurable f) (hfi : Integrable f (ν ⊗ₘ κ)) :
    StronglyMeasurable (integrableFibreMark κ f) ∧
    (∀ a, Integrable (fun y => integrableFibreMark κ f (a,y)) (κ a)) ∧
    (∀ᵐ a ∂ν, (fun y => integrableFibreMark κ f (a,y)) = (fun y => f (a,y))) ∧
    integrableFibreMark κ f =ᵐ[ν ⊗ₘ κ] f := by
  classical
  have hM : MeasurableSet {a | Integrable (fun y => f (a,y)) (κ a)} :=
    measurableSet_kernel_integrable (f := fun a y => f (a,y)) hf
  have hg : ∀ᵐ a ∂ν, Integrable (fun y => f (a,y)) (κ a) :=
    ((Measure.integrable_compProd_iff hfi.aestronglyMeasurable).mp hfi).1
  refine ⟨?_,?_,hg.mono (fun a ha => by funext y; simp [integrableFibreMark,ha]),?_⟩
  · exact hf.indicator (measurable_fst hM)
  · intro a
    by_cases ha : Integrable (fun y => f (a,y)) (κ a)
    · simp [integrableFibreMark,ha]
    · simp [integrableFibreMark,ha]
  · have hh := Measure.ae_compProd_of_ae_fst κ hM hg
    exact hh.mono fun z hz => by
      change Integrable (fun y => f (z.1,y)) (κ z.1) at hz
      simp [integrableFibreMark,hz]

end
end ColdStartV13.VisitKernelOUScoreMeasurability
