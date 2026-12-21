import ColdStartV13.V0808GainNativeWindowProjection
import ColdStartV13.VisitRetainedOUTimeBudget
import ColdStartV13.VisitGramGeometry
import ColdStartV13.VisitMomentumSemigroup
import ColdStartV13.VisitRetainedKernelLaw
import ColdStartV13.OUProjection
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Quantitative single-observation budget for the actual conditional vector read.
Core derivations below are scoped V08.08 copies of corresponding declarations at
0624dece: kernel OU score measurability, exact shifted derivative energy,
open support and derivative identification, projected mark Fubini, and
the value/Jacobian price. No project donor is rebound in its original namespace. -/
namespace ColdStartV13.V0808GainNativeWindowPrice.VisitKernelOUScoreMeasurability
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

open ColdStartV13.V0808GainCompactSideCE.Core (kernel_ouMark_measurable)
local notation "S" => (ℝ × A) × E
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
end ColdStartV13.V0808GainNativeWindowPrice.VisitKernelOUScoreMeasurability

namespace ColdStartV13.V0808GainNativeWindowPrice.VisitExactShiftedDerivativePrice
open MeasureTheory ProbabilityTheory
open ColdStartV13.V0808GainNativeWindowPrice.VisitKernelOUScoreMeasurability ColdStartV13.VisitRetainedOUTimeBudget
open ColdStartV13.OUIntegratedMark ColdStartV13.VisitMomentumClock
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section

variable {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

def sourceEnergy (ν : Measure A) (κ : Kernel A E) (f : A × E → F)
    (c v p : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, fibreEnergy κ f (ouPrecisionClock c v p) x ∂ν

theorem actual_source_energy_bound
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A×E → F) (hfM : StronglyMeasurable f) (hf : MemLp f 2 (ν ⊗ₘ κ))
    {c a b v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hb : a≤b) (hbv : b<v) :
    Measurable (sourceEnergy ν κ f c v) ∧
      (∫⁻ p in Set.Icc a b, sourceEnergy ν κ f c v p) ≤
        ENNReal.ofReal (8*v^2)*ENNReal.ofReal (∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)) := by
  let g := integrableFibreMark κ f
  obtain ⟨hgM,hgi,hgF,hgEq⟩ := integrableFibreMark_spec ν κ f hfM (hf.integrable (by norm_num))
  have hg : MemLp g 2 (ν ⊗ₘ κ) := hf.ae_eq hgEq.symm
  have hMeas : Measurable (Function.uncurry (fibreEnergy κ g)) :=
    fibreEnergy_measurable_of_observed κ g (kernel_ouMark_hs_energy_measurable κ g hgM hgi)
  have ht : Measurable (ouPrecisionClock c v) := by
    unfold ouPrecisionClock ColdStartV13.VisitSparePrecisionSpeed.spareLogGain
      ColdStartV13.VisitSparePrecisionSpeed.spareVariance
    fun_prop
  have hBorel : Measurable (sourceEnergy ν κ g c v) :=
    (hMeas.comp ((ht.comp measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
  have hE : sourceEnergy ν κ g c v = sourceEnergy ν κ f c v := by
    funext p
    apply lintegral_congr_ae
    filter_upwards [hgF] with x hx
    unfold fibreEnergy
    rw [hx]
  have hnorm : (∫ q, ‖g q‖^2 ∂(ν ⊗ₘ κ)) = ∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ) :=
    integral_congr_ae (hgEq.mono fun _ h => congrArg (fun m : F => ‖m‖^2) h)
  have hB : (∫⁻ p in Set.Icc a b, sourceEnergy ν κ g c v p) ≤
      ENNReal.ofReal (8*v^2)*ENNReal.ofReal (∫ q, ‖g q‖^2 ∂(ν ⊗ₘ κ)) :=
    retained_source_precision_time_budget ν κ hgM hg hMeas hc₀ hc₁ ha hb hbv
  rw [hE,hnorm] at hB
  exact ⟨hE ▸ hBorel,hB⟩

end
end ColdStartV13.V0808GainNativeWindowPrice.VisitExactShiftedDerivativePrice

namespace ColdStartV13.V0808GainNativeWindowPrice.VisitOUObservationFullSupport
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.HeatTail ColdStartV13.HeatEquation ColdStartV13.RelativeDeBruijn
open ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open ColdStartV13.V0808GainNativeWindowPrice.VisitKernelOUScoreMeasurability
open private clock_pos from ColdStartV13.OUIntegratedMark
noncomputable section

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Every nonempty open set has positive mass under the exact positive-time
lower Gaussian observation, even for singular high priors. -/
theorem observedPair_isOpenPosMeasure (p : Measure E) [IsProbabilityMeasure p]
    {t : ℝ} (ht : 0<t) :
    ((p.prod (stdGaussian E)).map (observedPair t)).IsOpenPosMeasure := by
  have hu := clock_pos ht
  have hD := gaussian_density_contDiff_pos p hu
  have hHeat : (heatLaw p (clock t)).IsOpenPosMeasure := by
    rw [heatLaw_eq_densityLaw p hu, densityLaw]
    exact (withDensity_absolutelyContinuous'
      (hD.1.continuous.measurable.ennreal_ofReal.aemeasurable)
      (Eventually.of_forall fun y => (ENNReal.ofReal_pos.mpr (hD.2 y)).ne')).isOpenPosMeasure
  let h := fun x : E => Real.exp (-t) • x
  have hh : Continuous h := continuous_const.smul continuous_id
  have hS : Function.Surjective h := by
    intro y
    refine ⟨Real.exp t • y,?_⟩
    simp only [h,smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]
  have hObs : (p.prod (stdGaussian E)).map (observedPair t) =
      (heatLaw p (clock t)).map h := by
    unfold heatLaw
    rw [Measure.map_map hh.measurable (by fun_prop)]
    rfl
  rw [hObs]
  exact hh.isOpenPosMeasure_map hS

/-- A canonical conditional-mean identity on the exact lower law identifies
the pointwise field and its derivative on that fibre, not just a version. -/
theorem exact_projected_mark_derivative (p : Measure E) [IsProbabilityMeasure p]
    {t : ℝ} (ht : 0<t) {f g : E → F} (hf : Integrable f p) (hg : Continuous g)
    (hProj : g =ᵐ[(p.prod (stdGaussian E)).map (observedPair t)] ouMark p f t) :
    g = ouMark p f t ∧ fderiv ℝ g = fderiv ℝ (ouMark p f t) := by
  let : ((p.prod (stdGaussian E)).map (observedPair t)).IsOpenPosMeasure :=
    observedPair_isOpenPosMeasure p ht
  have hC : Continuous (ouMark p f t) :=
    continuous_iff_continuousAt.mpr fun x => (ouMark_differentiable_all p hf t x).continuousAt
  have hEq := (Continuous.ae_eq_iff_eq _ hg hC).1 hProj
  exact ⟨hEq,hEq ▸ rfl⟩

end
end ColdStartV13.V0808GainNativeWindowPrice.VisitOUObservationFullSupport

namespace ColdStartV13.V0808GainNativeWindowPrice.VisitExactOUProjectionDerivative
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.HeatMarkCoupling ColdStartV13.OUIntegratedMark ColdStartV13.OUGradientBudget
open ColdStartV13.ConditionalFibres ColdStartV13.V0808GainNativeWindowPrice.VisitOUObservationFullSupport
open ColdStartV13.V0808GainNativeWindowPrice.VisitKernelOUScoreMeasurability ColdStartV13.V0808GainNativeWindowPrice.VisitExactShiftedDerivativePrice
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitRetainedOUTimeBudget
open ColdStartV13.GaussianHilbertSchmidt
open private clock_pos from ColdStartV13.OUIntegratedMark
open scoped MeasureTheory ProbabilityTheory ENNReal
open ColdStartV13.V0808GainCompactSideCE.Core (retained_physical_ou_condExp)
noncomputable section

variable {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
theorem physical_projected_derivative_identification
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    {t : ℝ} (ht : 0<t) {f g : A×E → F} (hfM : StronglyMeasurable f)
    (hf : Integrable f (ν ⊗ₘ κ))
    (hg : ∀ᵐ x ∂ν, Continuous (fun y => g (x,y)))
    (hp :
      let μ := ν ⊗ₘ κ.prod (Kernel.const A (stdGaussian E))
      let Z := fun z : A×(E×E) => (z.1, observedPair t z.2)
      μ[fun z : A×(E×E) => f (z.1,z.2.1) |
        (inferInstance : MeasurableSpace (A×E)).comap Z] =ᵐ[μ] fun z => g (Z z)) :
    ∀ᵐ x ∂ν, (fun y => g (x,y)) = ouMark (κ x) (fun y => f (x,y)) t ∧
      fderiv ℝ (fun y => g (x,y)) = fderiv ℝ (ouMark (κ x) (fun y => f (x,y)) t) := by
  have hce := (hp.symm.trans (retained_physical_ou_condExp ν κ ht hfM hf))
  have hFib := Measure.ae_ae_of_ae_compProd hce
  have hI := ((Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hf).1
  have hO : Measurable (observedPair (E:=E) t) := by unfold observedPair; fun_prop
  filter_upwards [hg,hFib,hI] with x hx hfx hi
  have hC : Continuous (ouMark (κ x) (fun y => f (x,y)) t) :=
    continuous_iff_continuousAt.mpr fun o =>
      (ouMark_differentiable_all (κ x) hi t o).continuousAt
  rw [Kernel.prod_apply,Kernel.const_apply] at hfx
  have hset : MeasurableSet {y | g (x,y) = ouMark (κ x) (fun y => f (x,y)) t y} :=
    measurableSet_eq_fun hx.measurable hC.measurable
  have hfx' : (fun y => g (x,y)) =ᵐ[((κ x).prod (stdGaussian E)).map (observedPair t)]
      ouMark (κ x) (fun y => f (x,y)) t := (ae_map_iff hO.aemeasurable hset).2 hfx
  exact exact_projected_mark_derivative (κ x) ht hi hx hfx'

end
end ColdStartV13.V0808GainNativeWindowPrice.VisitExactOUProjectionDerivative

namespace ColdStartV13.V0808GainNativeWindowPrice.VisitRawShiftedDerivativeEnergy
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open ColdStartV13.GaussianHilbertSchmidt ColdStartV13.VisitMomentumClock
open ColdStartV13.V0808GainNativeWindowPrice.VisitKernelOUScoreMeasurability ColdStartV13.V0808GainNativeWindowPrice.VisitExactShiftedDerivativePrice
open ColdStartV13.VisitRetainedOUTimeBudget
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section

variable {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

def rawDerivativeEnergy (κ : Kernel A E) (f : A×E → F) (c v : ℝ)
    (q : ℝ×(A×(E×E))) : ℝ :=
  hsSq (fderiv ℝ
    (ouMark (κ q.2.1) (fun y => integrableFibreMark κ f (q.2.1,y)) (ouPrecisionClock c v q.1))
    (observedPair (ouPrecisionClock c v q.1) q.2.2))

private theorem real_price_of_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D : Ω → ℝ)
    (hM : Measurable (fun q => ENNReal.ofReal (2*D q)))
    (hN : ∀ q, 0 ≤ D q) (v r : ℝ) (hr : 0 ≤ r)
    (hB : (∫⁻ q, ENNReal.ofReal (2*D q) ∂μ) ≤
      ENNReal.ofReal (8*v^2) * ENNReal.ofReal r) :
    Integrable D μ ∧ (∫ q, D q ∂μ) ≤ 4*v^2*r := by
  have h2 (q) : (ENNReal.ofReal (2*D q)).toReal = 2*D q :=
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (hN q))
  let B : ℝ≥0∞ := ENNReal.ofReal (8*v^2) * ENNReal.ofReal r
  have hBF : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hFin : (∫⁻ q, ENNReal.ofReal (2*D q) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top hBF hB
  have hInt₂ : Integrable (fun q => 2*D q) (μ) := by
    simpa only [h2] using integrable_toReal_of_lintegral_ne_top hM.aemeasurable hFin
  have hInt : Integrable D (μ) := by
    convert hInt₂.div_const 2 using 1
    funext q
    ring
  have hBR : B.toReal = 8*v^2*r := by
    dsimp only [B]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hr]
  have hTo :
      (∫ q, (ENNReal.ofReal (2*D q)).toReal ∂μ) =
        (∫⁻ q, ENNReal.ofReal (2*D q) ∂μ).toReal :=
    integral_toReal hM.aemeasurable (ae_lt_top hM hFin)
  have hR : (∫ q, 2*D q ∂μ) ≤ 8*v^2*r := by
    simpa only [h2] using hTo.trans_le ((ENNReal.toReal_mono hBF hB).trans_eq hBR)
  refine ⟨hInt,?_⟩
  rw [integral_const_mul] at hR
  linarith only [hR]


omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem raw_fubini (ζ : Measure ℝ) [SigmaFinite ζ]
    (ν : Measure A) [IsProbabilityMeasure ν] (η : Kernel A (E × E))
    [IsMarkovKernel η] (D : ℝ × (A × (E × E)) → ℝ≥0∞) (hD : Measurable D) :
    (∫⁻ q, D q ∂ζ.prod (ν ⊗ₘ η)) =
      ∫⁻ p, ∫⁻ x, ∫⁻ z, D (p,(x,z)) ∂(η x) ∂ν ∂ζ := by
  rw [lintegral_prod D hD.aemeasurable]
  apply lintegral_congr
  intro p
  have hm : Measurable (fun z : A × (E × E) => D (p,z)) :=
    hD.comp (measurable_const.prodMk measurable_id)
  exact Measure.lintegral_compProd hm

set_option maxHeartbeats 400000 in
/-- Actual Hilbert--Schmidt lower derivative is integrable over the
single chronological realization, not just separate fixed-p slices.
This is the L² hypothesis used in the mixed-term Cauchy–Schwarz bound. -/
theorem raw_shifted_derivative_integrable
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A×E → F) (hfM : StronglyMeasurable f) (hf : MemLp f 2 (ν ⊗ₘ κ))
    {c a b v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hb : a≤b) (hbv : b<v) :
    Integrable (rawDerivativeEnergy κ f c v)
      ((volume.restrict (Set.Icc a b)).prod
        (ν ⊗ₘ κ.prod (Kernel.const A (stdGaussian E)))) ∧
    (∫ q, rawDerivativeEnergy κ f c v q ∂((volume.restrict (Set.Icc a b)).prod
        (ν ⊗ₘ κ.prod (Kernel.const A (stdGaussian E))))) ≤
      4*v^2*(∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)) := by
  let ζ : Measure ℝ := volume.restrict (Set.Icc a b)
  let μ : Measure (A × (E × E)) := ν ⊗ₘ κ.prod (Kernel.const A (stdGaussian E))
  let D : ℝ × (A × (E × E)) → ℝ := rawDerivativeEnergy κ f c v
  let g : A × E → F := integrableFibreMark κ f
  change Integrable D (ζ.prod μ) ∧
    (∫ q, D q ∂(ζ.prod μ)) ≤ 4*v^2*(∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ))
  obtain ⟨hgM,hgi,hgF,hgEq⟩ := integrableFibreMark_spec ν κ f hfM (hf.integrable (by norm_num))
  have hLp : MemLp g 2 (ν ⊗ₘ κ) := hf.ae_eq hgEq.symm
  have ht : Measurable (ouPrecisionClock c v) := by
    unfold ouPrecisionClock ColdStartV13.VisitSparePrecisionSpeed.spareLogGain
      ColdStartV13.VisitSparePrecisionSpeed.spareVariance
    fun_prop
  have hO : Measurable (fun q : ℝ×(A×(E×E)) => ((ouPrecisionClock c v q.1,q.2.1),q.2.2)) :=
    ((ht.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hMC := (kernel_ouMark_hs_energy_measurable κ g hgM hgi).comp hO
  have hM : Measurable (fun q => ENNReal.ofReal (2*D q)) := by
    simpa only [Function.comp_def, rawDerivativeEnergy, g, D] using hMC
  have hEq :
      (∫⁻ q, ENNReal.ofReal (2*D q) ∂ζ.prod μ) =
        ∫⁻ p, sourceEnergy ν κ g c v p ∂ζ := by
    let η : Kernel A (E × E) := κ.prod (Kernel.const A (stdGaussian E))
    have h₁ := raw_fubini ζ ν η (fun q => ENNReal.ofReal (2*D q)) hM
    refine h₁.trans ?_
    apply lintegral_congr
    intro p
    apply lintegral_congr
    intro x
    dsimp only [η]
    rw [Kernel.prod_apply, Kernel.const_apply]
    rfl
  have hNorm : (∫ q, ‖g q‖^2 ∂(ν ⊗ₘ κ)) = ∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ) :=
    integral_congr_ae (hgEq.mono fun _ h => congrArg (fun q : F => ‖q‖^2) h)
  let r : ℝ := ∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)
  let B : ℝ≥0∞ := ENNReal.ofReal (8*v^2) * ENNReal.ofReal r
  have hBG : (∫⁻ p, sourceEnergy ν κ g c v p ∂ζ) ≤
      ENNReal.ofReal (8*v^2) * ENNReal.ofReal (∫ q, ‖g q‖^2 ∂(ν ⊗ₘ κ)) :=
    (actual_source_energy_bound ν κ g hgM hLp hc₀ hc₁ ha hb hbv).2
  have hB : (∫⁻ q, ENNReal.ofReal (2*D q) ∂ζ.prod μ) ≤ B := by
    rw [hEq]
    simpa only [B, r, ← hNorm] using hBG
  exact real_price_of_lintegral (ζ.prod μ) D hM (fun q => hsSq_nonneg _) v r
    (integral_nonneg (fun q => sq_nonneg _)) hB

end
end ColdStartV13.V0808GainNativeWindowPrice.VisitRawShiftedDerivativeEnergy

namespace ColdStartV13.V0808GainNativeWindowPrice.VisitActualWeightedShiftedWindow
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace Gradient
noncomputable section

theorem high_forget {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (γ : Measure E) [IsProbabilityMeasure γ] :
    MeasurePreserving (fun z : A×(E×E) => (z.1,z.2.1)) (ν ⊗ₘ κ.prod (Kernel.const A γ)) (ν ⊗ₘ κ) := by
  have hm : Measurable (fun z : A×(E×E) => (z.1,z.2.1)) := by fun_prop
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.compProd_apply (hm hs),Measure.compProd_apply hs]
  apply lintegral_congr
  intro a
  rw [Kernel.prod_apply,Kernel.const_apply]
  have hp : MeasurePreserving Prod.fst ((κ a).prod γ) (κ a) := measurePreserving_fst
  exact hp.measure_preimage (measurable_prodMk_left hs).nullMeasurableSet

end
end ColdStartV13.V0808GainNativeWindowPrice.VisitActualWeightedShiftedWindow

namespace ColdStartV13.V0808GainNativeWindowPrice.VisitLiteralShiftedEasyTerm
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUIntegratedMark ColdStartV13.OUGradientBudget ColdStartV13.VisitMomentumClock
open ColdStartV13.V0808GainNativeWindowPrice.VisitKernelOUScoreMeasurability ColdStartV13.V0808GainNativeWindowPrice.VisitRawShiftedDerivativeEnergy
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace
noncomputable section

variable {A I K : Type*} [MeasurableSpace A] [Fintype I] [Fintype K] [DecidableEq K]
local notation "E" => V I
local notation "F" => V K
local notation "Ω" => A×(E×E)
local notation "B" => EuclideanSpace.basisFun I ℝ

def physicalMarkDerivative {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (κ : Kernel A E) (f : A×E → G) (c v : ℝ) (q : ℝ×Ω) : E →L[ℝ] G :=
  fderiv ℝ
    (ouMark (κ q.2.1) (fun y => integrableFibreMark κ f (q.2.1,y)) (ouPrecisionClock c v q.1))
    (observedPair (ouPrecisionClock c v q.1) q.2.2)

theorem physicalMarkDerivative_apply_measurable {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G]
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A×E → G) (hfM : StronglyMeasurable f) (hf : Integrable f (ν ⊗ₘ κ))
    (c v : ℝ) (i : I) :
    Measurable (fun q : ℝ×Ω => physicalMarkDerivative κ f c v q (B i)) := by
  obtain ⟨hgM,hgi,_,_⟩ := integrableFibreMark_spec ν κ f hfM hf
  have ht : Measurable (ouPrecisionClock c v) := by
    unfold ouPrecisionClock ColdStartV13.VisitSparePrecisionSpeed.spareLogGain
      ColdStartV13.VisitSparePrecisionSpeed.spareVariance
    fun_prop
  let O := fun q : ℝ×Ω => ((ouPrecisionClock c v q.1,q.2.1),observedPair (ouPrecisionClock c v q.1) q.2.2)
  have hO : Measurable O := by
    unfold O observedPair clock
    fun_prop
  have hMC := (kernel_ouMark_derivative_measurable κ (integrableFibreMark κ f) hgM hgi (B i)).comp hO
  simpa only [Function.comp_def, O, physicalMarkDerivative] using hMC

theorem hsSq_basis {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] [CompleteSpace G] (D : E →L[ℝ] G) :
    (∑ i, ‖D (B i)‖^2) = ColdStartV13.GaussianHilbertSchmidt.hsSq D := by
  have h₁ := ColdStartV13.VisitGramGeometry.hs_adjoint B (stdOrthonormalBasis ℝ G) D
  have h₂ := ColdStartV13.VisitGramGeometry.hs_adjoint (stdOrthonormalBasis ℝ E) (stdOrthonormalBasis ℝ G) D
  exact h₁.symm.trans h₂

end
end ColdStartV13.V0808GainNativeWindowPrice.VisitLiteralShiftedEasyTerm


namespace ColdStartV13.V0808GainNativeWindowPrice.VisitActualGibbsMixedEasy
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitMomentumClock ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open ColdStartV13.V0808GainNativeWindowPrice.VisitLiteralShiftedEasyTerm ColdStartV13.V0808GainNativeWindowPrice.VisitKernelOUScoreMeasurability
open scoped MeasureTheory ProbabilityTheory
noncomputable section

variable {I : Type*} [Fintype I]
local notation "E" => V I
local notation "Γ" => stdGaussian E
local notation "Ω" => E×(E×E)
local notation "S" => E×E

/-- A true lower projected smooth field has exactly the raw-tape partial
momentum derivative in the priced shift, with no exceptional observation
depending on the momentum differentiation direction. -/
theorem physical_actual_projection_derivative
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E E) [IsMarkovKernel κ]
    (U l : S → G) (hm : StronglyMeasurable U) (hi : Integrable U (ν ⊗ₘ κ))
    {c v p : ℝ} (ht : 0 < ouPrecisionClock c v p)
    (hcont : ∀ᵐ x ∂ν, Continuous (fun o => l (x,o))) :
    let t := ouPrecisionClock c v p
    let μ := ν ⊗ₘ κ.prod (Kernel.const E Γ)
    let Z := fun z : Ω => (z.1,observedPair t z.2)
    let M := (inferInstance : MeasurableSpace S).comap Z
    (μ[fun q : Ω => U (q.1,q.2.1) | M] =ᵐ[μ] fun q => l (Z q)) →
    ∀ᵐ q ∂μ, fderiv ℝ (fun o => l (q.1,o)) (Z q).2 = physicalMarkDerivative κ U c v (p,q) := by
  intro t μ Z M hCE
  dsimp only [M] at hCE
  clear M
  have h := V0808GainNativeWindowPrice.VisitExactOUProjectionDerivative.physical_projected_derivative_identification
    ν κ (t:=t) ht hm hi hcont hCE
  have he := (integrableFibreMark_spec ν κ U hm hi).2.2.1
  have hFst : MeasurePreserving (Prod.fst : Ω→E) μ ν :=
    ⟨measurable_fst,Measure.fst_compProd ν _⟩
  have ha : ∀ᵐ x ∂ν, ∀ z : E×E, fderiv ℝ (fun o => l (x,o)) (observedPair t z) =
      physicalMarkDerivative κ U c v (p,(x,z)) := by
    filter_upwards [h,he] with x hx heq
    intro z
    unfold physicalMarkDerivative
    rw [heq]
    exact congrFun hx.2 (observedPair t z)
  have hp : ∀ᵐ q ∂μ, ∀ z : E×E, fderiv ℝ (fun o => l (q.1,o)) (observedPair t z) =
      physicalMarkDerivative κ U c v (p,(q.1,z)) := hFst.quasiMeasurePreserving.tendsto_ae ha
  exact hp.mono (fun q hq => hq q.2)

end
end ColdStartV13.V0808GainNativeWindowPrice.VisitActualGibbsMixedEasy

namespace ColdStartV13.V0808GainNativeWindowPrice.VisitHardProjectedOUPrice
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUGradientBudget ColdStartV13.VisitMomentumClock
open ColdStartV13.V0808GainNativeWindowPrice.VisitRawShiftedDerivativeEnergy ColdStartV13.V0808GainNativeWindowPrice.VisitLiteralShiftedEasyTerm
open ColdStartV13.V0808GainNativeWindowPrice.VisitActualGibbsMixedEasy (physical_actual_projection_derivative)
open ColdStartV13.OUProjection (integral_sq_norm_sub_condExp memLp_condExp)
open ColdStartV13.V0808GainNativeWindowPrice.VisitActualWeightedShiftedWindow (high_forget)
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Ω" => X×(X×X)
local notation "Γ" => stdGaussian X
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

set_option maxHeartbeats 620000 in
/-- The precise two window budgets required by the signed correction use
a single projection of an actual high mark. Both the lower L² and the
momentum HS derivative are paid by the same source moment, for rectangular
as well as vector marks. No lower derivative bound is a hypothesis. -/
theorem actual_projected_value_and_jac (ν : Measure X) [IsProbabilityMeasure ν]
    (κ : Kernel X X) [IsMarkovKernel κ] (F : S→Y) (f : ℝ→S→Y) (hm : StronglyMeasurable F)
    (hF : MemLp F 2 (ν ⊗ₘ κ)) {c a v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hv : a+1<v) :
    let ζ := (volume : Measure ℝ).restrict (Set.Icc a (a+1))
    let μ := ν ⊗ₘ κ.prod (Kernel.const X Γ)
    let t := ouPrecisionClock c v
    let Z := fun p (z : Ω) => (z.1,observedPair (t p) z.2)
    let W := fun (s : ℝ×Ω) => ‖f s.1 (Z s.1 s.2)‖^2
    let D := fun (s : ℝ×Ω) => ∑ i, ‖fderiv ℝ (fun o => f s.1 (s.2.1,o)) (Z s.1 s.2).2
      (EuclideanSpace.basisFun I ℝ i)‖^2
    (∀ᵐ p ∂ζ, ∀ᵐ x ∂ν, Continuous (fun o => f p (x,o))) →
    (∀ᵐ p ∂ζ, μ[fun z : Ω => F (z.1,z.2.1) | (inferInstance : MeasurableSpace S).comap (Z p)]
      =ᵐ[μ] fun z => f p (Z p z)) →
    AEStronglyMeasurable W (ζ.prod μ) → Measurable D →
    Integrable W (ζ.prod μ) ∧ Integrable D (ζ.prod μ) ∧
    (∫ s, (1+4*v)*W s+D s ∂ζ.prod μ) ≤
      (1+4*v+4*v^2)*(∫ z, ‖F z‖^2 ∂ν ⊗ₘ κ) := by
  intro ζ μ t Z W D hfc hce hWM hDM
  have hhi := high_forget ν κ Γ
  let fhi := fun z : Ω => F (z.1,z.2.1)
  have hfhi : MemLp fhi 2 μ := hF.comp_measurePreserving hhi
  have hu : (∫ z, ‖fhi z‖^2 ∂μ) = ∫ z, ‖F z‖^2 ∂ν ⊗ₘ κ := by
    let H : Ω→S := fun z => (z.1,z.2.1)
    have hMap : μ.map H = ν ⊗ₘ κ := hhi.map_eq
    rw [←hMap]
    exact (integral_map hhi.measurable.aemeasurable (hm.norm.pow 2).aestronglyMeasurable).symm
  let E₀ := ∫ z, ‖F z‖^2 ∂ν ⊗ₘ κ
  have hW : ∀ᵐ p ∂ζ, Integrable (fun z => W (p,z)) μ ∧ (∫ z, W (p,z) ∂μ) ≤ E₀ := by
    filter_upwards [hce] with p hCE
    have hobs : Measurable (observedPair (E:=X) (t p)) := by unfold observedPair; fun_prop
    have hZ : Measurable (Z p) := measurable_fst.prodMk (hobs.comp measurable_snd)
    have hm' := hZ.comap_le
    let m := (inferInstance : MeasurableSpace S).comap (Z p)
    change μ[fhi | m] =ᵐ[μ] fun z => f p (Z p z) at hCE
    have hC : MemLp (fun z => f p (Z p z)) 2 μ := (memLp_condExp hm' hfhi).ae_eq hCE
    refine ⟨hC.integrable_norm_pow (p:=2) (by norm_num),?_⟩
    have he := hCE.mono fun z hz => congrArg (fun y : Y => ‖y‖^2) hz
    have hpy := integral_sq_norm_sub_condExp hm' hfhi
    have hnn : 0 ≤ ∫ z, ‖fhi z-μ[fhi | m] z‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    change (∫ z, ‖f p (Z p z)‖^2 ∂μ) ≤ _
    rw [←integral_congr_ae he]
    change (∫ z, ‖μ[fhi | m] z‖^2 ∂μ) ≤ _
    change (∫ z, ‖μ[fhi | m] z‖^2 ∂μ) ≤ ∫ z, ‖F z‖^2 ∂ν ⊗ₘ κ
    rw [←hu]
    linarith only [hpy,hnn]
  have hM : AEStronglyMeasurable (fun p => ∫ z, W (p,z) ∂μ) ζ := hWM.integral_prod_right'
  have hI : Integrable (fun p => ∫ z, W (p,z) ∂μ) ζ :=
    (integrable_const E₀).mono' hM (hW.mono fun p hp => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun z => sq_nonneg ‖f p (Z p z)‖))]
      exact hp.2)
  have hWI : Integrable W (ζ.prod μ) := (integrable_prod_iff hWM).2 ⟨hW.mono fun _ hp => hp.1, by
    simpa only [W,Real.norm_of_nonneg (sq_nonneg _)] using hI⟩
  have hWcap : (∫ s, W s ∂ζ.prod μ) ≤ E₀ := by
    rw [integral_prod W hWI]
    refine (integral_mono_ae hI (integrable_const E₀) (hW.mono fun _ hp => hp.2)).trans_eq ?_
    rw [integral_const]
    have hmass : ζ.real Set.univ=1 := by simp [ζ, Measure.real, Real.volume_Icc]
    rw [hmass,one_smul]
  have htraw := raw_shifted_derivative_integrable ν κ F hm hF hc₀ hc₁ ha (by linarith : a≤a+1) hv
  have ht : ∀ᵐ p ∂ζ, 0<t p := (ae_restrict_mem measurableSet_Icc).mono (fun p hp =>
    clock_image_positive hc₀ hc₁ ha (by linarith : a≤a+1) hv ⟨p,hp,rfl⟩)
  have heD : ∀ᵐ p ∂ζ, ∀ᵐ q ∂μ, D (p,q) = rawDerivativeEnergy κ F c v (p,q) := by
    filter_upwards [hfc,hce,ht] with p hcont hCE htp
    have e := physical_actual_projection_derivative ν κ F (f p) hm (hF.integrable (by norm_num)) htp hcont hCE
    filter_upwards [e] with q hq
    change (∑ i, ‖fderiv ℝ (fun o => f p (q.1,o)) (Z p q).2 (EuclideanSpace.basisFun I ℝ i)‖^2) = _
    rw [hq,hsSq_basis]
    rfl
  have hRawM : Measurable (rawDerivativeEnergy κ F c v) := by
    have hcoord (i:I) := physicalMarkDerivative_apply_measurable ν κ F hm (hF.integrable (by norm_num)) c v i
    have eq : rawDerivativeEnergy κ F c v = fun q => ∑ i, ‖physicalMarkDerivative κ F c v q (EuclideanSpace.basisFun I ℝ i)‖^2 := funext (fun q => (hsSq_basis (physicalMarkDerivative κ F c v q)).symm)
    rw [eq]
    exact Finset.measurable_sum _ (fun i _ => (hcoord i).norm.pow_const 2)
  have hDa : D =ᵐ[ζ.prod μ] rawDerivativeEnergy κ F c v :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hDM hRawM)).2 heD
  have hDI : Integrable D (ζ.prod μ) := htraw.1.congr hDa.symm
  refine ⟨hWI,hDI,?_⟩
  rw [integral_add (hWI.const_mul _) hDI,integral_const_mul,integral_congr_ae hDa]
  calc
    _ ≤ (1+4*v)*E₀+4*v^2*E₀ := add_le_add (mul_le_mul_of_nonneg_left hWcap (by linarith)) htraw.2
    _ = _ := by dsimp [E₀]; ring
end
end ColdStartV13.V0808GainNativeWindowPrice.VisitHardProjectedOUPrice

namespace ColdStartV13.V0808GainNativeWindowPrice.VisitHardProjectedFubini
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumSemigroup
open ColdStartV13.VisitMomentumClock ColdStartV13.OUGradientBudget
open scoped MeasureTheory ProbabilityTheory
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Ω" => X×(X×X)
local notation "Γ" => stdGaussian X

set_option maxHeartbeats 590000 in
/-- Exact bridge from the projected Gaussian tape budget to the conditional
lower observed law used in the noncompact form. No equality or
integrability of physical price integrals is assumed. -/
theorem prices_to_observed_fibres
    (ν : Measure X) [IsProbabilityMeasure ν] (κhi : Kernel X X)
    [IsMarkovKernel κhi] {c a v : ℝ}
    (ρ : ℝ → X → Measure X)
    (hLo : ∀ p ∈ Set.Icc a (a+1), ∀ x, ρ p x = ((κhi x).prod Γ).map (observedPair (ouPrecisionClock c v p)))
    (P : ℝ×S → ℝ) (hPm : Measurable P) (hP : ∀ q, 0 ≤ P q) :
    let ζ := (volume : Measure ℝ).restrict (Set.Icc a (a+1))
    let η := κhi.prod (Kernel.const X Γ)
    let μ := ν ⊗ₘ η
    let t := ouPrecisionClock c v
    let H := fun (s : ℝ×Ω) => P (s.1,(s.2.1,observedPair (t s.1) s.2.2))
    let G := fun (s : ℝ×X) => ∫ o, P (s.1,(s.2,o)) ∂ρ s.1 s.2
    Integrable H (ζ.prod μ) → Integrable G (ζ.prod ν) ∧
      (∫ s, G s ∂ζ.prod ν) = ∫ s, H s ∂ζ.prod μ := by
  intro ζ η μ t H G hI
  let raw := fun (p : ℝ) (x : X) (z : X×X) => P (p,(x,observedPair (t p) z))
  let E := fun (s : ℝ×X) => ∫ z, raw s.1 s.2 z ∂η s.2
  let η' : Kernel (ℝ×X) (X×X) := η.comap (Prod.snd : ℝ×X → X) measurable_snd
  have hM : Measurable (fun q : (ℝ×X)×(X×X) => raw q.1.1 q.1.2 q.2) := by
    have ht : Measurable t := by
      unfold t ouPrecisionClock VisitSparePrecisionSpeed.spareLogGain VisitSparePrecisionSpeed.spareVariance
      fun_prop
    apply hPm.comp
    refine (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk ?_)
    unfold observedPair OUIntegratedMark.clock
    fun_prop
  have hE : StronglyMeasurable E :=
    StronglyMeasurable.integral_kernel_prod_right (κ:=η') (f:=fun s z => raw s.1 s.2 z) hM.stronglyMeasurable
  have hE₀ (s : ℝ×X) : 0≤E s := integral_nonneg fun z => hP _
  have hIF : ∀ᵐ p ∂ζ, Integrable (fun x => E (p,x)) ν ∧
      (∫ x, E (p,x) ∂ν)=∫ q, H (p,q) ∂μ := by
    filter_upwards [hI.prod_right_ae] with p hp
    exact ⟨hp.integral_compProd,(Measure.integral_compProd hp).symm⟩
  have hER : Integrable E (ζ.prod ν) := by
    apply (integrable_prod_iff hE.aestronglyMeasurable).2
    refine ⟨hIF.mono fun _ hp => hp.1,?_⟩
    apply hI.integral_prod_left.congr
    filter_upwards [hIF] with p hp
    simp only [Real.norm_of_nonneg (hE₀ _)]
    exact hp.2.symm
  have heq : E =ᵐ[ζ.prod ν] G := by
    have hin : ∀ᵐ s : ℝ×X ∂ζ.prod ν, s.1∈Set.Icc a (a+1) :=
      (Measure.quasiMeasurePreserving_fst (μ:=ζ) (ν:=ν)).ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hin] with s hs
    have hm : Measurable (fun o => P (s.1,(s.2,o))) :=
      hPm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have ho : Measurable (observedPair (E:=X) (t s.1)) := by unfold observedPair; fun_prop
    dsimp only [E,G,η]
    rw [Kernel.prod_apply,Kernel.const_apply,hLo _ hs s.2,integral_map ho.aemeasurable hm.aestronglyMeasurable]
  refine ⟨hER.congr heq,?_⟩
  rw [←integral_congr_ae heq,integral_prod _ hER,integral_prod _ hI]
  exact integral_congr_ae (hIF.mono fun _ hp => hp.2)

end
end ColdStartV13.V0808GainNativeWindowPrice.VisitHardProjectedFubini

namespace ColdStartV13.V0808GainNativeWindowPrice.VisitHardMarkPrice
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.OUGradientBudget ColdStartV13.VisitMomentumClock

open ColdStartV13.V0808GainNativeWindowPrice.VisitHardProjectedFubini ColdStartV13.V0808GainNativeWindowPrice.VisitHardProjectedOUPrice
open scoped MeasureTheory ProbabilityTheory
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Ω" => X×(X×X)
local notation "Γ" => stdGaussian X
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

def jac (F : X→Y) (o : X) := ∑i : I, ‖fderiv ℝ F o (basisDir i)‖^2
omit [CompleteSpace Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem jac_nonneg (F : X→Y) (o : X) : 0≤jac F o :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

def price (ρ : ℝ→X→Measure X) (v : ℝ) (f : ℝ→S→Y) (s : ℝ×X) :=
  (1+4*v)*(∫ o, ‖f s.1 (s.2,o)‖^2 ∂ρ s.1 s.2) +
  ∫ o, jac (fun o => f s.1 (s.2,o)) o ∂ρ s.1 s.2

set_option maxHeartbeats 650000 in
/-- Rowwise lower Gibbs prices of an actual projected mark are bounded
by its upper source energy. Both absolute-gain and interpolated clocks
are admitted: in the latter case the relative OU clock has c=0. -/
theorem observed_mark_price (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X)
    [IsMarkovKernel κ] (F : S→Y) (f : ℝ→S→Y) (hm : StronglyMeasurable F)
    (hF : MemLp F 2 (ν ⊗ₘ κ)) {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : a+1<v)
    (ρ : ℝ→X→Measure X)
    (hLo : ∀ p ∈ Set.Icc a (a+1), ∀ x, ρ p x = ((κ x).prod Γ).map (observedPair (ouPrecisionClock c v p)))
    (hw : Measurable (fun s : ℝ×S => ‖f s.1 s.2‖^2))
    (hd : Measurable (fun s : ℝ×S => jac (fun o => f s.1 (s.2.1,o)) s.2.2)) :
    let ζ := (volume : Measure ℝ).restrict (Set.Icc a (a+1))
    let μ := ν ⊗ₘ κ.prod (Kernel.const X Γ)
    let Z := fun p (z : Ω) => (z.1,observedPair (ouPrecisionClock c v p) z.2)
    (∀ᵐ p ∂ζ, ∀ᵐ x ∂ν, Continuous (fun o => f p (x,o))) →
    (∀ᵐ p ∂ζ, μ[fun z : Ω => F (z.1,z.2.1) | (inferInstance : MeasurableSpace S).comap (Z p)]
      =ᵐ[μ] fun z => f p (Z p z)) →
    Integrable (price ρ v f) (ζ.prod ν) ∧
      (∫ s, price ρ v f s ∂ζ.prod ν) ≤ (1+4*v+4*v^2)*(∫ z, ‖F z‖^2 ∂ν ⊗ₘ κ) := by
  intro ζ μ Z hfc hce
  let W := fun s : ℝ×S => ‖f s.1 s.2‖^2
  let D := fun s : ℝ×S => jac (fun o => f s.1 (s.2.1,o)) s.2.2
  let H := fun s : ℝ×Ω => (s.1,Z s.1 s.2)
  have hHm : Measurable H := by
    have ht : Measurable (ouPrecisionClock c v) := by
      unfold ouPrecisionClock VisitSparePrecisionSpeed.spareLogGain VisitSparePrecisionSpeed.spareVariance
      fun_prop
    unfold H Z observedPair OUIntegratedMark.clock
    fun_prop
  have hb (i : I) : EuclideanSpace.basisFun I ℝ i = basisDir i := EuclideanSpace.basisFun_apply I ℝ i
  have hDM : Measurable (fun s : ℝ×Ω => ∑ i, ‖fderiv ℝ (fun o => f s.1 (s.2.1,o))
        (Z s.1 s.2).2 (EuclideanSpace.basisFun I ℝ i)‖^2) := by
    simp_rw [hb]
    exact hd.comp hHm
  obtain ⟨hWI,hDI,hcap⟩ := actual_projected_value_and_jac ν κ F f hm hF hc hc' ha hv hfc hce
    ((hw.comp hHm).stronglyMeasurable.aestronglyMeasurable) hDM
  simp_rw [hb] at hDI hcap
  let wf := fun s : ℝ×X => ∫ o, W (s.1,(s.2,o)) ∂ρ s.1 s.2
  let df := fun s : ℝ×X => ∫ o, D (s.1,(s.2,o)) ∂ρ s.1 s.2
  obtain ⟨hwI,hwe⟩ := prices_to_observed_fibres ν κ ρ hLo W hw (fun s => sq_nonneg _) hWI
  obtain ⟨hdI,hde⟩ := prices_to_observed_fibres ν κ ρ hLo D hd (fun s => jac_nonneg _ _) hDI
  change Integrable wf (ζ.prod ν) at hwI
  change Integrable df (ζ.prod ν) at hdI
  refine ⟨(hwI.const_mul _).add hdI,?_⟩
  change (∫ s, (1+4*v)*wf s+df s ∂ζ.prod ν) ≤ _
  rw [integral_add (hwI.const_mul _) hdI, integral_const_mul, hwe, hde]
  rw [integral_add (hWI.const_mul _) hDI,integral_const_mul] at hcap
  exact hcap
end
end ColdStartV13.V0808GainNativeWindowPrice.VisitHardMarkPrice

namespace ColdStartV13.V0808GainNativeWindowPrice
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace InformationTheory
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitSparePhysical ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitMomentumClock ColdStartV13.OUIntegratedMark ColdStartV13.OUGradientBudget
open ColdStartV13.V0808GainCompactDisintegration
open ColdStartV13.V0808GainCompactCanonicalMark (filled filled_cont)
open ColdStartV13.V0808GainCompactSideMark (retainedSwap retainedSwap_prob sideSpareKernel sideSpareKernel_markov)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitNativeTraceReinsertion ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitActualPhaseMomentumL2 (score)
open ColdStartV13.VisitAmbientGainPDE (mid)
open ColdStartV13.VisitSparePrecisionSpeed (spareLogGain spareVariance)
open ColdStartV13.VisitTerminalBorelJets (jet)
open ColdStartV13.V0808GainCompactSideCE.Core (kernel_ouMark_measurable retained_physical_ou_condExp)
open ColdStartV13.V0808GainCompactSideCE (compProd_section)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
open scoped ENNReal RealInnerProductSpace MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1400000
variable {d : ℕ}
local notation "X" => Space d


open ColdStartV13.V0808GainNativeWindowPrice.VisitHardMarkPrice (price jac)
open ColdStartV13.VisitMomentumSemigroup (physical_lower_law_matches_observedPair)
open ColdStartV13.VisitSparePrecisionSpeed (spare_variance_bounds)
open ColdStartV13.V0808GainNativeWindowPrice.VisitHardMarkPrice (observed_mark_price)
private theorem low_law {n : ℕ} (K : Kernel (State d n) X) [IsMarkovKernel K]
    (m : State d n→X) (hm : Measurable m) {c p v : ℝ} (hc : 0≤c) (hc' : c≤1/128)
    (hp : 10≤p) (hpv : p<v) (a : ArraySpace n d) (x : X) :
    sourceSpareKernel K (fun _=>c) m p (x,a) =
    ((sourceSpareKernel K (fun _=>c) m v (x,a)).prod (stdGaussian X)).map
      (observedPair (ouPrecisionClock c v p)) := by
  let : IsMarkovKernel (sourceSparePrior K (fun _=>c) m) :=
    sourceSparePrior_markov K measurable_const hm
  have hc1 : c<1 := by linarith
  have ht := clock_image_positive hc hc' hp (le_refl p) hpv ⟨p,⟨le_rfl,le_rfl⟩,rfl⟩
  rw [sourceSpareKernel_apply K measurable_const hm p (x,a) hc1,
    sourceSpareKernel_apply K measurable_const hm v (x,a) hc1]
  exact physical_lower_law_matches_observedPair _ hc hc' hp hpv.le ht.le

private theorem literal_weight {X' : Type*} [MeasurableSpace X'] (ν : Measure X')
    [IsProbabilityMeasure ν] {c u : ℝ} (hc : 0≤c) (hc' : c≤1/128) (hu : 10≤u)
    (P : ℝ×X'→ℝ) (χ : ℝ→ℝ) (hm : Measurable χ) (hb : ∀p,0≤χ p ∧ χ p≤1)
    (S : ℝ) (hP : ∀s,0≤P s) :
    let T := (volume : Measure ℝ).restrict (Icc u (u+1))
    let W := fun s : ℝ×X'=> |χ s.1 * (Real.sqrt (spareVariance c s.1))⁻¹^2 * P s|
    Integrable P (T.prod ν) → ((∫s,P s ∂T.prod ν)≤S) →
    Integrable W (T.prod ν) ∧ ((∫s,W s ∂T.prod ν)≤(10/9:ℝ)*S) := by
  intro T W hI hB
  let k := fun p=>χ p * (Real.sqrt (spareVariance c p))⁻¹^2
  have km : Measurable k := by unfold k spareVariance; fun_prop
  have hWM : AEStronglyMeasurable W (T.prod ν) :=
    ((km.comp measurable_fst).aestronglyMeasurable.mul hI.aestronglyMeasurable).norm
  have hmem : ∀ᵐ s : ℝ×X' ∂T.prod ν,s.1∈Icc u (u+1) :=
    (Measure.quasiMeasurePreserving_fst (μ:=T) (ν:=ν)).ae (ae_restrict_mem measurableSet_Icc)
  have hbnd : ∀ᵐ s ∂T.prod ν,W s≤(10/9:ℝ)*P s := by
    filter_upwards [hmem] with s hs
    have hlo := (spare_variance_bounds hc hc' (hu.trans hs.1)).1
    have hpos : 0<spareVariance c s.1 := by linarith
    have hk : (Real.sqrt (spareVariance c s.1))⁻¹^2≤(10/9:ℝ) := by
      rw [inv_pow, Real.sq_sqrt hpos.le, inv_le_iff_one_le_mul₀ hpos]
      linarith
    dsimp only [W]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hb _).1 (sq_nonneg _)) (hP _))]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (sq_nonneg _) (hb _).2).trans hk) (hP _)
  have hWI : Integrable W (T.prod ν) := (hI.const_mul (10/9:ℝ)).mono' hWM (by
    filter_upwards [hbnd] with s hs
    rwa [Real.norm_of_nonneg (abs_nonneg _)] )
  refine ⟨hWI,(integral_mono_ae hWI (hI.const_mul _) hbnd).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hB (by norm_num)
variable {grid H h m rows : ℕ} {q L : ℝ}
local notation "n" => VisitActualTraceSlots.physicalCount grid h + VisitStackAuxiliaryFullLabels.size grid h
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)

set_option maxHeartbeats 1600000 in
theorem actual (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) (μ : Measure X) [IsProbabilityMeasure μ]
    (hg : 1≤grid) (ζ : Reduction grid H) (hH : H=h+1) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (r : Slots (n+1) m) (hr : r.rows.Nodup) (hof : (Fin.last n)∉r.rows)
    (e : Tape X m≃Tape X m) (he : ContDiff ℝ 3 e) (hi' : ContDiff ℝ 3 e.symm)
    {u v : ℝ} (hu : 10≤u) (huv : u+1<v) :
    let Λ := phaseLaw F depth ξ history (step+1)
    let θ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw F depth ξ history step) (baseLaw rows (depth+1) d) θ
      (frozenImpulse F depth (history step).1 (history step).2)
    let k := V0808CanonicalOldLikelihood.canonical P θ ξ
    let E := chart r hr e
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (step+1)).1
    let η := physicalCoeffs (hH ▸ ζ : Reduction grid (h+1)) s
    let c := ∑i,(η i)^2
    let m := contraction η ∘ E.symm
    let ρ := Λ.map Prod.swap
    let M := lawSource id η E ρ (stdGaussian A)
    letI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    letI : IsProbabilityMeasure M := lawSource_prob id measurable_id η E (VisitTraceExtension.parallelChart_jets r.pack r.fill (pack_fill r hr) e he hi').1.continuous ρ (stdGaussian A)
    let K := sourceSpareKernel M.condKernel (fun _=>c) m v
    let z := fun b=>observedMark (k b) b (column (hH ▸ ζ : Reduction grid (h+1)) s b) E ∘ filled (Fin.last n)

    letI : IsMarkovKernel K := sourceSpareKernel_markov M.condKernel measurable_const
      ((contraction η).continuous.measurable.comp (VisitTraceExtension.parallelChart_jets r.pack r.fill (pack_fill r hr) e he hi').2.continuous.measurable) v
    let R := retainedSwap M.fst
    letI := retainedSwap_prob M.fst
    let κ := sideSpareKernel K
    letI := sideSpareKernel_markov K

    ∀ᵐ a ∂R.fst,
      let ψ := fun w : X×X=>z v ((w.1,a),w.2)
      let φ := fun p (w : X×X)=>z (max 10 p) ((w.1,a),w.2)
      let Kₐ := κ.comap (Prod.mk a) measurable_prodMk_left
      let ρₐ := fun p (x : X)=>sourceSpareKernel M.condKernel (fun _=>c) m p (x,a)
      let T := (volume : Measure ℝ).restrict (Icc u (u+1))
      let Pₐ := price ρₐ v φ
      let Sₐ := (1+4*v+4*v^2)*(∫y,‖ψ y‖^2 ∂R.condKernel a ⊗ₘ Kₐ)
      Integrable Pₐ (T.prod (R.condKernel a)) ∧
      (∫s,Pₐ s ∂T.prod (R.condKernel a))≤Sₐ ∧
      ∀χ : ℝ→ℝ, Measurable χ → (∀p,0≤χ p ∧ χ p≤1) →
        let W := fun s : ℝ×X => |χ s.1 * (Real.sqrt (spareVariance c s.1))⁻¹^2 * Pₐ s|
        Integrable W (T.prod (R.condKernel a)) ∧
        (∫s,W s ∂T.prod (R.condKernel a))≤(10/9:ℝ)*Sₐ := by
  intro Λ θ P k E
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (step+1)).1
  let : IsProbabilityMeasure (heatLaw μ 1) := isProbabilityMeasure_heatLaw μ 1
  intro η c m ρ M
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  have hJ := VisitTraceExtension.parallelChart_jets r.pack r.fill (pack_fill r hr) e he hi'
  let : IsProbabilityMeasure M := lawSource_prob id measurable_id η E hJ.1.continuous ρ (stdGaussian A)
  intro K z
  let : IsMarkovKernel K := sourceSpareKernel_markov M.condKernel measurable_const
    ((contraction η).continuous.measurable.comp hJ.2.continuous.measurable) v
  intro R κ
  let : IsProbabilityMeasure R := retainedSwap_prob M.fst
  let : IsMarkovKernel κ := sideSpareKernel_markov K
  have hη : VisitCoefficientPhysicalPath.mass η≤1/128 := by
    change VisitCoefficientPhysicalPath.mass (physicalCoeffs _ s)≤1/128
    rw [VisitStackAuxiliaryColumnIdentity.physical_mass]
    exact (VisitCoefficientPhysicalPath.retained_mass hg _ s).trans
      (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  have hc₀ : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)

  have hm : Measurable m := (contraction η).continuous.measurable.comp hJ.2.continuous.measurable
  have hbase := V0808GainNativeWindowProjection.actual F depth hξ history step μ hg ζ hH hs r hr hof e he hi' hu huv
  filter_upwards [hbase] with a ha
  let ψ := fun w : X×X=>z v ((w.1,a),w.2)
  let φ := fun p (w : X×X)=>z (max 10 p) ((w.1,a),w.2)
  let Kₐ := κ.comap (Prod.mk a) measurable_prodMk_left
  let ρₐ := fun p (x : X)=>sourceSpareKernel M.condKernel (fun _=>c) m p (x,a)
  let T := (volume : Measure ℝ).restrict (Icc u (u+1))
  have hLo (p : ℝ) (hp : p∈Icc u (u+1)) (x : X) :
      ρₐ p x=((Kₐ x).prod (stdGaussian X)).map (observedPair (ouPrecisionClock c v p)) := by
    exact low_law M.condKernel m hm hc₀ hη (hu.trans hp.1) (hp.2.trans_lt huv) a x
  obtain ⟨hmψ,hLp,hmφ,hmJ,hct,hce⟩ := ha
  have hlow := observed_mark_price (R.condKernel a) Kₐ ψ φ hmψ hLp hc₀ hη hu huv ρₐ hLo
    (hmφ.norm.pow_const 2) hmJ
    ((ae_restrict_mem measurableSet_Icc).mono (fun p hp=>Eventually.of_forall (hct p hp))) hce
  refine ⟨hlow.1,hlow.2,?_⟩
  intro χ hχ hbound
  apply literal_weight (R.condKernel a) hc₀ hη hu (price ρₐ v φ) χ hχ hbound _ _ hlow.1 hlow.2
  intro s
  unfold price
  exact add_nonneg (mul_nonneg (by linarith) (integral_nonneg (fun _=>sq_nonneg _)))
    (integral_nonneg (fun _=>VisitHardMarkPrice.jac_nonneg _ _))
end
end ColdStartV13.V0808GainNativeWindowPrice
#assert_standard_axioms ColdStartV13.V0808GainNativeWindowPrice.actual
#print axioms ColdStartV13.V0808GainNativeWindowPrice.actual
