import ColdStartV13.VisitExactOUProjectionDerivative
import ColdStartV13.VisitGeneralGainFacts

namespace ColdStartV13.VisitGeneralRawDerivativeEnergy
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open ColdStartV13.GaussianHilbertSchmidt ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitKernelOUScoreMeasurability ColdStartV13.VisitExactShiftedDerivativePrice
open ColdStartV13.VisitRetainedOUTimeBudget ColdStartV13.VisitGeneralGainBudget ColdStartV13.VisitGeneralGainClock
open Set
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 1024

variable {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

def rawDerivativeEnergy (κ : Kernel A E) (f : A×E → F) (t : ℝ→ℝ)
    (q : ℝ×(A×(E×E))) : ℝ :=
  hsSq (fderiv ℝ
    (ouMark (κ q.2.1) (fun y => integrableFibreMark κ f (q.2.1,y)) (t q.1))
    (observedPair (t q.1) q.2.2))

set_option maxHeartbeats 340000 in
omit [CompleteSpace F] in
theorem raw_energy_identity
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A×E → F) (hfM : StronglyMeasurable f) (hf : Integrable f (ν ⊗ₘ κ))
    (t : ℝ→ℝ) (ht : Measurable t) (ζ : Measure ℝ) [SFinite ζ] :
    let μ := ν ⊗ₘ κ.prod (Kernel.const A (stdGaussian E))
    let D := rawDerivativeEnergy κ f t
    let g := integrableFibreMark κ f
    Measurable (fun q => ENNReal.ofReal (2*D q)) ∧
    (∫⁻ q, ENNReal.ofReal (2*D q) ∂ζ.prod μ) =
      ∫⁻ p,∫⁻ x,fibreEnergy κ g (t p) x ∂ν ∂ζ := by
  intro μ D g
  obtain ⟨hgM,hgi,_,_⟩ := integrableFibreMark_spec ν κ f hfM hf
  have hO : Measurable (fun q : ℝ×(A×(E×E)) => ((t q.1,q.2.1),q.2.2)) :=
    ((ht.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hm₀ := kernel_ouMark_hs_energy_measurable κ g hgM hgi
  have hM : Measurable (fun q => ENNReal.ofReal (2*D q)) := by
    simpa only [Function.comp_def,D,rawDerivativeEnergy,g] using hm₀.comp hO
  refine ⟨hM,?_⟩
  rw [lintegral_prod (ν:=μ) (μ:=ζ) _ hM.aemeasurable]
  apply lintegral_congr
  intro p
  have hm : Measurable (fun z : A×(E×E) => ENNReal.ofReal (2*D (p,z))) :=
    hM.comp (measurable_const.prodMk measurable_id)
  let K := κ.prod (Kernel.const A (stdGaussian E))
  change (∫⁻ q, ENNReal.ofReal (2*D (p,q)) ∂ν ⊗ₘ K) = _
  rw [Measure.lintegral_compProd (μ:=ν) (κ:=K) hm]
  refine lintegral_congr (fun x=>?_ )
  simp only [K,Kernel.prod_apply,Kernel.const_apply,fibreEnergy,D,rawDerivativeEnergy,g]

#print axioms raw_energy_identity

set_option maxHeartbeats 750000 in
/-- Actual Hilbert--Schmidt lower derivative is integrable over the
single chronological realization, not just separate fixed-p slices.
This is the L² hypothesis used in the mixed-term Cauchy–Schwarz bound. -/
theorem raw_shifted_derivative_integrable
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A×E → F) (hfM : StronglyMeasurable f) (hf : MemLp f 2 (ν ⊗ₘ κ))
    {gain speed : ℝ→ℝ} {a v m : ℝ}
    (w : Window gain speed a v m) (ht : Measurable (time gain v)) :
    let ζ := (volume : Measure ℝ).restrict (Set.Icc a (a+1))
    let μ := ν ⊗ₘ κ.prod (Kernel.const A (stdGaussian E))
    Integrable (rawDerivativeEnergy κ f (time gain v)) (ζ.prod μ) ∧
    (∫ q, rawDerivativeEnergy κ f (time gain v) q ∂ζ.prod μ) ≤
      (v^2/m/2)*(∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)) := by
  intro ζ μ
  let D := rawDerivativeEnergy κ f (time gain v)
  let g := integrableFibreMark κ f
  obtain ⟨hgM,hgi,hgF,hgEq⟩ := integrableFibreMark_spec ν κ f hfM (hf.integrable (by norm_num))
  have hLp : MemLp g 2 (ν ⊗ₘ κ) := hf.ae_eq hgEq.symm
  let t := time gain v
  obtain ⟨hM,hEq⟩ := raw_energy_identity ν κ f hfM (hf.integrable (by norm_num)) t ht ζ
  have hN (q : ℝ×(A×(E×E))) : 0≤D q := hsSq_nonneg _
  have h2 (q : ℝ×(A×(E×E))) : (ENNReal.ofReal (2*D q)).toReal = 2*D q :=
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (hN q))
  have hNorm : (∫ q, ‖g q‖^2 ∂(ν ⊗ₘ κ)) = ∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ) :=
    integral_congr_ae (hgEq.mono fun _ h => congrArg (fun q : F => ‖q‖^2) h)
  have hE := kernel_ouMark_hs_energy_measurable κ g hgM hgi
  have hMeas := fibreEnergy_measurable_of_observed κ g hE
  have hB : (∫⁻ q, ENNReal.ofReal (2*D q) ∂ζ.prod μ) ≤
      ENNReal.ofReal (v^2/m)*ENNReal.ofReal (∫ q, ‖f q‖^2 ∂ν ⊗ₘ κ) := by
    calc
      _ = ∫⁻ p, (∫⁻ x,fibreEnergy κ g (t p) x ∂ν) ∂ζ := hEq
      _ ≤ ENNReal.ofReal (v^2/m)*ENNReal.ofReal (∫ q,‖g q‖^2 ∂ν ⊗ₘ κ) :=
        mark_budget w ν κ (f:=g) hgM hLp hMeas
      _ = _ := congrArg (fun x:ℝ=>ENNReal.ofReal (v^2/m)*ENNReal.ofReal x) hNorm
  have hFin : (∫⁻ q, ENNReal.ofReal (2*D q) ∂ζ.prod μ) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hB
  have hInt₂ : Integrable (fun q => 2*D q) (ζ.prod μ) := by
    have h := integrable_toReal_of_lintegral_ne_top hM.aemeasurable hFin
    change Integrable (fun q => (ENNReal.ofReal (2*D q)).toReal) (ζ.prod μ) at h
    simpa only [h2] using h
  have hInt : Integrable D (ζ.prod μ) := by
    convert hInt₂.div_const 2 using 1
    funext q
    ring
  have hR : (∫ q, 2*D q ∂ζ.prod μ) ≤ (v^2/m)*(∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)) := by
    have hAux := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hB
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) w.rate.le),
      ENNReal.toReal_ofReal (integral_nonneg fun q => sq_nonneg _)] at hAux
    rw [← integral_toReal hM.aemeasurable (ae_lt_top hM hFin)] at hAux
    change (∫ q,(ENNReal.ofReal (2*D q)).toReal ∂ζ.prod μ) ≤
      (v^2/m)*(∫ q, ‖f q‖^2 ∂ν ⊗ₘ κ) at hAux
    simpa only [h2] using hAux
  refine ⟨hInt,?_⟩
  rw [integral_const_mul] at hR
  change (∫ q, D q ∂ζ.prod μ) ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm _ 2]
  exact hR

#print axioms raw_shifted_derivative_integrable
end
end ColdStartV13.VisitGeneralRawDerivativeEnergy
