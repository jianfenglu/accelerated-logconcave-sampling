import ColdStartV13.V0808MixedHeldNativeOUHaarJoint
import Mathlib.Probability.Kernel.Composition.WithDensity

/-! Normalize the lower-first Haar density of the original OU triple.
The normalizer is the true lower marginal, not a chosen log-density
representative. Positivity is earned from the original positive high
density and Gaussian transition, and finiteness from the actual finite
high-spare Haar section. -/
namespace ColdStartV13.V0808MixedHeldNativeOUBayes
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.HeatEquation (weight prefactor)
open ColdStartV13.V0808MixedHeldNativeOUTransition (trans variance positive_variance)
open ColdStartV13.V0808MixedHeldNativeOUTriple (triple dropHigh)
open ColdStartV13.V0808MixedHeldNativeOUHaarJoint
  (hiBase tapeBase swapSpares densityLo densityLo_measurable)
noncomputable section
variable {Q O : Type*} [MeasurableSpace Q] [MeasurableSpace O]

def mass (μ : Measure O) (d : Q×O→ℝ≥0∞) (q : Q) : ℝ≥0∞ :=
  ∫⁻ o,d (q,o) ∂μ

def posterior (μ : Measure O) [SFinite μ] (d : Q×O→ℝ≥0∞) : Kernel Q O :=
  (Kernel.const Q μ).withDensity (fun q o=>d (q,o)/(mass μ d q))

theorem measurable_mass (μ : Measure O) [SFinite μ] (d : Q×O→ℝ≥0∞) (hd : Measurable d) :
    Measurable (mass μ d) := hd.lintegral_prod_right'

theorem normalized (μ : Measure O) [SFinite μ] (d : Q×O→ℝ≥0∞) (hd : Measurable d)
    (hZ : ∀q,mass μ d q≠0 ∧ mass μ d q≠⊤) :
    IsMarkovKernel (posterior μ d) := by
  have hF : Measurable (Function.uncurry (fun q o=>d (q,o)/(mass μ d q))) :=
    hd.div ((measurable_mass μ d hd).comp measurable_fst)
  constructor
  intro q
  constructor
  rw [posterior,Kernel.withDensity_apply _ hF,Kernel.const_apply,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  simp_rw [div_eq_mul_inv]
  have hDq : Measurable (fun o : O=>d (q,o)) := hd.comp measurable_prodMk_left
  rw [lintegral_mul_const _ hDq]
  change (mass μ d q)*(mass μ d q)⁻¹=1
  rw [mul_comm,ENNReal.inv_mul_cancel (hZ q).1 (hZ q).2]

theorem disintegrates (ν : Measure Q) [SFinite ν] (μ : Measure O) [SFinite μ]
    (d : Q×O→ℝ≥0∞) (hd : Measurable d) (hZ : ∀q,mass μ d q≠0 ∧ mass μ d q≠⊤) :
    let K := posterior μ d
    let low := ν.withDensity (mass μ d)
    IsMarkovKernel K ∧ low ⊗ₘ K=(ν.prod μ).withDensity d := by
  intro K low
  have hK : IsMarkovKernel K := normalized μ d hd hZ
  let : IsMarkovKernel ((Kernel.const Q μ).withDensity (fun q o=>d (q,o)/(mass μ d q))) := hK
  refine ⟨hK,?_⟩
  have hF : Measurable (Function.uncurry (fun q o=>d (q,o)/(mass μ d q))) :=
    hd.div ((measurable_mass μ d hd).comp measurable_fst)
  change (ν.withDensity (mass μ d)) ⊗ₘ (Kernel.const Q μ).withDensity
    (fun q o=>d (q,o)/(mass μ d q))=(ν.prod μ).withDensity d
  rw [Measure.withDensity_compProd_withDensity (κ:=Kernel.const Q μ)
    (measurable_mass μ d hd) hF,Measure.compProd_const]
  apply congrArg ((ν.prod μ).withDensity)
  funext p
  calc
    _ = d p * ((mass μ d p.1)⁻¹ * mass μ d p.1) := by rw [div_eq_mul_inv]; ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel (hZ p.1).1 (hZ p.1).2,mul_one]

variable {n : ℕ} {A : Type*} [MeasurableSpace A]
local notation "X" => VisitArrayConditioning.Space n
local notation "V" => (volume : Measure X)

theorem transition_bound {s : ℝ} (hs : 0<s) (o y : X) :
    0<V0808MixedHeldNativeOUTransition.trans s o y ∧ V0808MixedHeldNativeOUTransition.trans s o y≤ENNReal.ofReal (prefactor X (variance s)) := by
  have hv := positive_variance hs
  have hP : 0<prefactor X (variance s) := by unfold prefactor;positivity
  unfold V0808MixedHeldNativeOUTransition.trans
  refine ⟨ENNReal.ofReal_pos.mpr (mul_pos hP (Real.exp_pos _)),?_⟩
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_of_le_one_right hP.le
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

theorem native_mass {s : ℝ} (hs : 0<s) (f : A×X→ℝ≥0∞) (hf : Measurable f)
    (hP : ∀z,0<f z) (hFinite : ∀a,(∫⁻ o,f (a,o) ∂V)≠⊤) (q : A×X) :
    mass V (densityLo s f) q≠0 ∧ mass V (densityLo s f) q≠⊤ := by
  have hM : Measurable (fun o : X=>densityLo s f (q,o)) :=
    (densityLo_measurable s f hf).comp measurable_prodMk_left
  have hS : Function.support (fun o : X=>densityLo s f (q,o))=univ := by
    apply Set.eq_univ_of_forall
    intro o
    exact (ENNReal.mul_pos (hP (q.1,o)).ne' (transition_bound hs o q.2).1.ne').ne'
  have hPos : 0<mass V (densityLo s f) q := by
    rw [mass,lintegral_pos_iff_support hM,hS]
    exact Measure.measure_univ_pos.mpr (NeZero.ne V)
  let L := ENNReal.ofReal (prefactor X (variance s))
  have hB : mass V (densityLo s f) q≤ (∫⁻ o,f (q.1,o) ∂V)*L := by
    have hFq : Measurable (fun o : X=>f (q.1,o)) := hf.comp measurable_prodMk_left
    rw [←lintegral_mul_const _ hFq]
    exact lintegral_mono (fun o=>mul_le_mul_right (transition_bound hs o q.2).2 _)
  exact ⟨hPos.ne',(hB.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (hFinite q.1))
    ENNReal.ofReal_lt_top)).ne⟩

/-- The posterior is disintegrated against the original lower output,
namely the same triple with only the actual high spare dropped. -/
theorem actual (ν : Measure A) [SFinite ν] {s : ℝ} (hs : 0<s)
    (f : A×X→ℝ≥0∞) (hf : Measurable f) (hP : ∀z,0<f z)
    (hFinite : ∀a,(∫⁻ o,f (a,o) ∂V)≠⊤) :
    let hi := (hiBase ν).withDensity f
    let τ := (hi.prod (stdGaussian X)).map (triple s)
    let K := posterior V (densityLo s f)
    let low := τ.map dropHigh
    IsMarkovKernel K ∧ low=(hiBase ν).withDensity (mass V (densityLo s f)) ∧
      τ.map swapSpares=low ⊗ₘ K := by
  intro hi τ K low
  let d := densityLo s f
  let m := (hiBase ν).withDensity (mass V d)
  have hd : Measurable d := densityLo_measurable s f hf
  have hτ : τ.map swapSpares=(tapeBase ν).withDensity d :=
    V0808MixedHeldNativeOUHaarJoint.actual ν hs f hf
  obtain ⟨hK,hD⟩ := disintegrates (hiBase ν) V d hd (native_mass hs f hf hP hFinite)
  change IsMarkovKernel K at hK
  let : IsMarkovKernel K := hK
  have hJ : τ.map swapSpares=m ⊗ₘ K := hτ.trans hD.symm
  have hL : low=m := by
    have h := congrArg (fun μ : Measure ((A×X)×X)=>μ.fst) hJ
    rw [Measure.fst,Measure.map_map measurable_fst swapSpares.measurable,Measure.fst_compProd] at h
    exact h
  exact ⟨hK,hL,by rw [hL];exact hJ⟩

end
end ColdStartV13.V0808MixedHeldNativeOUBayes
#assert_standard_axioms ColdStartV13.V0808MixedHeldNativeOUBayes.native_mass
#print axioms ColdStartV13.V0808MixedHeldNativeOUBayes.native_mass
#assert_standard_axioms ColdStartV13.V0808MixedHeldNativeOUBayes.actual
#print axioms ColdStartV13.V0808MixedHeldNativeOUBayes.actual
