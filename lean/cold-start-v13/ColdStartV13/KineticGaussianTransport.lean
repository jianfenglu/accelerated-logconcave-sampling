import ColdStartV13.StandardAxiomAudit
import ColdStartV13.GibbsTransportAllLaws
import ColdStartV13.ApproxLMCTransfer
import ColdStartV13.HeatEntropyEndpoint
import ColdStartV13.HeatEndpoint
import ColdStartV13.ObservationLaw
import ColdStartV13.Reuse.TauCeti.ConditionalKL
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # Gaussian conditional transport at a prescribed first marginal

Integrate bounded Kantorovich tests against both disintegrations,
rather than measurably selecting a family of conditional optimal plans.
-/
namespace ColdStartV13.KineticGaussianTransport
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.TransportFromLSI ColdStartV13.QuadraticDualityBridge
open ColdStartV13.QuadraticTransportDuality ColdStartV13.TauCetiPort
open ColdStartV13.GibbsCurvature ColdStartV13.GibbsTransportAllLaws
open ColdStartV13.ApproxLMCTransfer
open ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity
open scoped ENNReal ProbabilityTheory BoundedContinuousFunction
noncomputable section

variable {A E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The common-first-marginal transport inequality follows directly from
the fibrewise quadratic costs, by integrating Kantorovich potentials. -/
theorem mixture_transport_entropy (μ : Measure A) [IsProbabilityMeasure μ]
    (χ κ : Kernel A E) [IsMarkovKernel χ] [IsMarkovKernel κ]
    {c : ℝ} (hc : 0 < c)
    (hP : MemLp id 2 (μ ⊗ₘ χ).snd) (hR : MemLp id 2 (μ ⊗ₘ κ).snd)
    (hLocal : ∀ a, ENNReal.ofReal c * primalHalfW2Sq (χ a) (κ a) ≤ klDiv (χ a) (κ a)) :
    ENNReal.ofReal c * primalHalfW2Sq (μ ⊗ₘ χ).snd (μ ⊗ₘ κ).snd ≤
      klDiv (μ ⊗ₘ χ) (μ ⊗ₘ κ) := by
  classical
  rw [quadratic_Kantorovich_duality _ _ hP hR,dualHalfW2Sq,ENNReal.mul_iSup]
  refine iSup_le fun a => ?_
  let f := a.1.1
  let g := a.1.2
  let F := fun x => c*((∫ z, g z ∂(χ x))-(∫ z, f z ∂(κ x)))
  have hA (x : A) : ENNReal.ofReal (F x) ≤ klDiv (χ x) (κ x) := by
    have h := le_iSup (fun w : {w : (E →ᵇ ℝ)×(E →ᵇ ℝ) // AdmissiblePair w.1 w.2} =>
      ENNReal.ofReal ((∫ y, w.1.2 y ∂(χ x)) - ∫ y, w.1.1 y ∂(κ x))) a
    have h' := mul_le_mul_of_nonneg_left (h.trans (dualHalfW2Sq_le_primalHalfW2Sq (χ x) (κ x)))
      (show 0 ≤ ENNReal.ofReal c from bot_le)
    rw [← ENNReal.ofReal_mul hc.le] at h'
    exact h'.trans (hLocal x)
  have hFI (j : E →ᵇ ℝ) (ζ : Kernel A E) [IsMarkovKernel ζ] :
      Integrable (fun x => ∫ z, j z ∂(ζ x)) μ := by
    have hM : StronglyMeasurable (fun x => ∫ z, j z ∂(ζ x)) :=
      j.continuous.stronglyMeasurable.integral_kernel
    refine Integrable.of_bound hM.aestronglyMeasurable ‖j‖ (Eventually.of_forall fun x => ?_)
    apply (norm_integral_le_integral_norm _).trans
    have hi : Integrable (fun z => ‖j z‖) (ζ x) :=
      Integrable.of_bound j.continuous.norm.aestronglyMeasurable ‖j‖
        (Eventually.of_forall fun y => by simpa only [norm_norm] using j.norm_coe_le_norm y)
    simpa only [integral_const,probReal_univ,one_smul] using
      (integral_mono hi (integrable_const ‖j‖) fun z => j.norm_coe_le_norm z)
  have hI : Integrable F μ := ((hFI g χ).sub (hFI f κ)).const_mul _
  have hImax : Integrable (fun x => max (F x) 0) μ := hI.sup (integrable_const 0)
  have hInt (j : E →ᵇ ℝ) (ζ : Kernel A E) [IsMarkovKernel ζ] :
      (∫ x, (∫ z, j z ∂(ζ x)) ∂μ) = ∫ z, j z ∂(μ ⊗ₘ ζ).snd := by
    rw [Measure.snd,integral_map measurable_snd.aemeasurable j.continuous.aestronglyMeasurable]
    have hi : Integrable (fun z : A×E => j z.2) (μ ⊗ₘ ζ) := Integrable.of_bound
      (j.continuous.measurable.comp measurable_snd).aestronglyMeasurable ‖j‖
        (Eventually.of_forall fun z => j.norm_coe_le_norm z.2)
    exact (Measure.integral_compProd hi).symm
  change ENNReal.ofReal c * ENNReal.ofReal ((∫ y, g y ∂(μ ⊗ₘ χ).snd) -
    ∫ y, f y ∂(μ ⊗ₘ κ).snd) ≤ _
  rw [← ENNReal.ofReal_mul hc.le,← hInt g χ,← hInt f κ,← integral_sub (hFI g χ) (hFI f κ),
    ← integral_const_mul]
  change ENNReal.ofReal (∫ x, F x ∂μ) ≤ _
  apply (ENNReal.ofReal_le_ofReal (integral_mono hI hImax (fun _ => le_max_left _ _))).trans
  rw [ofReal_integral_eq_lintegral_ofReal hImax (Eventually.of_forall fun _ => le_max_right _ _),
    klDiv_compProd_right]
  apply lintegral_mono
  intro x
  change ENNReal.ofReal (max (F x) 0) ≤ klDiv (χ x) (κ x)
  rw [ENNReal.ofReal_max,ENNReal.ofReal_zero]
  exact max_le (hA x) (by positivity)

/-- The physical positive-variance Gaussian is the Gibbs law of its
translated quadratic potential. -/
private theorem gaussianStep_gibbs {b : ℝ} (hb : 0 < b) (x : E) :
    gaussianStep id (b^2) x = gibbs (fun z : E => ‖z-x‖^2/(2*b^2)) := by
  let C := GaussianPosterior.prefactor E b
  let U := fun z : E => ‖z-x‖^2/(2*b^2)
  have hU : Continuous U := by unfold U; fun_prop
  let A := gaussianStep id (b^2) x
  let : IsMarkovKernel (gaussianStep (id : E→E) (b^2)) :=
    gaussianStep_markov id measurable_id _
  let : IsProbabilityMeasure A := inferInstanceAs (IsProbabilityMeasure (gaussianStep id (b^2) x))
  have hC : 0 < C := by unfold C GaussianPosterior.prefactor; positivity
  have hA : A = (volume : Measure E).withDensity
      (fun z => ENNReal.ofReal (C*Real.exp (-U z))) := by
    unfold A
    rw [gaussianStep_apply id measurable_id]
    have hmap : (stdGaussian E).map (fun z : E => id x + Real.sqrt (b^2) • z) =
        ((stdGaussian E).map (fun z : E => Real.sqrt (b^2) • z)).map (MeasurableEquiv.addLeft x) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    have hV : (volume : Measure E).map (MeasurableEquiv.addLeft x) = volume :=
      Measure.IsAddLeftInvariant.map_add_left_eq_self x
    rw [hmap,map_sqrt_smul_stdGaussian_eq_withDensity (b^2) (sq_pos_of_pos hb),
      ColdStartV13.Reuse.Samplinglib.RadonNikodym.measurableEquiv_map_withDensity
        (MeasurableEquiv.addLeft x) _ (by fun_prop),hV]
    congr 1
    funext z
    simp [C,U,GaussianPosterior.prefactor,MeasurableEquiv.addLeft,sub_eq_add_neg,add_comm,neg_div]
  have hM : Measurable (fun z => C*Real.exp (-U z)) :=
    (hU.neg.rexp.const_mul C).measurable
  have hMass : (∫⁻ z : E, ENNReal.ofReal (C*Real.exp (-U z)) ∂volume) = 1 := by
    have ht := measure_univ (μ:=A)
    rw [hA,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at ht
    exact ht
  have hI : Integrable (fun z => C*Real.exp (-U z)) (volume : Measure E) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hM.aestronglyMeasurable
      (Eventually.of_forall fun _ => mul_nonneg hC.le (Real.exp_nonneg _))).mp
    rw [hMass]
    exact ENNReal.one_ne_top
  have hN := hMass
  rw [
    ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ =>
      mul_nonneg hC.le (Real.exp_nonneg _)),integral_const_mul,← ENNReal.ofReal_one] at hN
  have hCI := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hC.le
    (integral_nonneg (fun _ => Real.exp_nonneg _))) zero_le_one).mp hN
  have hC' : (∫ z : E, Real.exp (-U z))⁻¹ = C := by
    rw [← mul_inv_cancel_right₀ (show (∫ z : E, Real.exp (-U z)) ≠ 0 by
      intro hz; rw [hz,mul_zero] at hCI; norm_num at hCI) C,hCI,one_mul]
  change A = gibbs U
  rw [hA,gibbs,Measure.tilted]
  congr 1
  funext z
  rw [div_eq_mul_inv,hC',mul_comm]

/-- A translated Gaussian of variance b² satisfies T₂ with sharp coefficient 1/b². -/
theorem gaussianStep_transport [Nontrivial E] (P : Measure E) [IsProbabilityMeasure P]
    {b : ℝ} (hb : 0 < b) (x : E) :
    ENNReal.ofReal (b^2)⁻¹ * primalHalfW2Sq P (gaussianStep id (b^2) x) ≤
      klDiv P (gaussianStep id (b^2) x) := by
  let U := fun z : E => ‖z-x‖^2/(2*b^2)
  have hU : Continuous U := by unfold U; fun_prop
  have hsc : StrongConvexOn univ (b^2)⁻¹ U := by
    rw [strongConvexOn_iff_convex]
    have hA : (fun z => U z-(b^2)⁻¹/2*‖z‖^2) =
        fun z => ‖x‖^2/(2*b^2) - inner ℝ z x/(b^2) := by
      funext z
      unfold U
      rw [norm_sub_sq_real]
      field_simp [hb.ne']
      ring
    rw [hA]
    refine ⟨convex_univ,?_⟩
    intro z hz w hw a c ha hc hac
    simp only [inner_add_left,real_inner_smul_left]
    simp only [smul_eq_mul]
    apply le_of_eq
    calc
      _ = (a+c)*(‖x‖^2/(2*b^2)) - (a*inner ℝ z x+c*inner ℝ w x)/(b^2) := by
        rw [hac,one_mul]
      _ = _ := by ring
  rw [gaussianStep_gibbs hb x]
  exact gibbs_quadraticTransport_all P (by positivity) hU hsc

/-- Actual conditional Gaussian lower bound when the retained first
marginal of Q already matches the reference. -/
theorem forward_transport_lower [Nontrivial E]
    (ρ : Measure E) [IsProbabilityMeasure ρ] (Q : Measure (E×E)) [IsProbabilityMeasure Q]
    {b : ℝ} (hb : 0 < b) (hQ : Q.fst = ρ) (hP : MemLp id 2 Q.snd)
    (hR : MemLp id 2 (HeatTail.heatLaw ρ (b^2))) :
    ENNReal.ofReal (b^2)⁻¹ * primalHalfW2Sq Q.snd (HeatTail.heatLaw ρ (b^2)) ≤
      klDiv Q (gaussianJoint ρ id (b^2)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let K := gaussianStep (id : E→E) (b^2)
  let : IsMarkovKernel K := gaussianStep_markov id measurable_id _
  have hRef : ρ ⊗ₘ K = gaussianJoint ρ id (b^2) :=
    (gaussianJoint_eq_compProd ρ id measurable_id (b^2)).symm
  have hRefS : (gaussianJoint ρ id (b^2)).snd = HeatTail.heatLaw ρ (b^2) := by
    unfold gaussianJoint Measure.snd HeatTail.heatLaw
    rw [Measure.map_map measurable_snd (by fun_prop)]
    rfl
  have hD : ρ ⊗ₘ Q.condKernel = Q := hQ ▸ Q.disintegrate Q.condKernel
  have H := mixture_transport_entropy ρ Q.condKernel K (c:=(b^2)⁻¹) (by positivity)
    (hD.symm ▸ hP) (hRef.symm ▸ hRefS.symm ▸ hR)
    (fun x => gaussianStep_transport (Q.condKernel x) hb x)
  rwa [hD,hRef,hRefS] at H

end
end ColdStartV13.KineticGaussianTransport

#print axioms ColdStartV13.KineticGaussianTransport.mixture_transport_entropy
#print axioms ColdStartV13.KineticGaussianTransport.gaussianStep_transport
#print axioms ColdStartV13.KineticGaussianTransport.forward_transport_lower

#assert_standard_axioms ColdStartV13.KineticGaussianTransport.mixture_transport_entropy
#assert_standard_axioms ColdStartV13.KineticGaussianTransport.gaussianStep_transport
#assert_standard_axioms ColdStartV13.KineticGaussianTransport.forward_transport_lower
