import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitPhysicalSourceKernels
import ColdStartV13.VisitParametricRetainedMap
import ColdStartV13.VisitMomentumRegression
import ColdStartV13.RetainedWarmLikelihood
import ColdStartV13.VisitNativeAncestralDensity
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.Disintegration.Unique

/-! Native physical split and canonical Haar normalization only. The
normalizing positive retained factor cancels literally. Freeze one unit
spare prior once; do not reselect its disintegration at finite precision. -/

namespace ColdStartV13.V0808GainSameLawFibre
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 950000
variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]

def mass (γ : Measure E) (f : A×E→ℝ≥0∞) (a : A) :=
  ∫⁻ y,f (a,y) ∂γ

def fibre (γ : Measure E) [SFinite γ] (f : A×E→ℝ≥0∞) : Kernel A E :=
  (Kernel.const A γ).withDensity (fun a y=>(mass γ f a)⁻¹*f (a,y))

theorem mass_measurable (γ : Measure E) [SFinite γ] (f : A×E→ℝ≥0∞) (hf : Measurable f) :
    Measurable (mass γ f) := hf.lintegral_prod_right'

theorem fibre_measurable (γ : Measure E) [SFinite γ] (f : A×E→ℝ≥0∞) (hf : Measurable f) :
    Measurable (Function.uncurry (fun a y=>(mass γ f a)⁻¹*f (a,y))) :=
  ((mass_measurable γ f hf).inv.comp measurable_fst).mul hf

theorem fibre_apply (γ : Measure E) [SFinite γ] (f : A×E→ℝ≥0∞) (hf : Measurable f) (a : A) :
    fibre γ f a=γ.withDensity (fun y=>(mass γ f a)⁻¹*f (a,y)) := by
  unfold fibre
  rw [Kernel.withDensity_apply _ (fibre_measurable γ f hf),Kernel.const_apply]

theorem fibre_markov (γ : Measure E) [SFinite γ] (f : A×E→ℝ≥0∞) (hf : Measurable f)
    (h0 : ∀ a,mass γ f a≠0) (hFin : ∀ a,mass γ f a≠⊤) :
    IsMarkovKernel (fibre γ f) := by
  refine ⟨fun a=>⟨?_⟩⟩
  rw [fibre_apply γ f hf,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hmA : Measurable (fun x : E=>f (a,x)) := hf.comp measurable_prodMk_left
  calc
    _ = (mass γ f a)⁻¹*mass γ f a := lintegral_const_mul _ hmA
    _ = 1 := ENNReal.inv_mul_cancel (h0 a) (hFin a)

theorem disintegration_identity (μ : Measure A) [SFinite μ] (γ : Measure E) [SFinite γ]
    (f : A×E→ℝ≥0∞) (hf : Measurable f) (h0 : ∀ a,mass γ f a≠0) (hFin : ∀ a,mass γ f a≠⊤) :
    (μ.prod γ).withDensity f=(μ.withDensity (mass γ f)) ⊗ₘ fibre γ f := by
  let : IsMarkovKernel (fibre γ f) := fibre_markov γ f hf h0 hFin
  let : IsSFiniteKernel ((Kernel.const A γ).withDensity (fun a y=>(mass γ f a)⁻¹*f (a,y))) := by
    change IsSFiniteKernel (fibre γ f)
    infer_instance
  have h := Measure.withDensity_compProd_withDensity (μ:=μ) (κ:=Kernel.const A γ)
    (mass_measurable γ f hf) (fibre_measurable γ f hf)
  rw [Measure.compProd_const] at h
  refine Eq.trans ?_ h.symm
  congr 1
  funext z
  rw [←mul_assoc,ENNReal.mul_inv_cancel (h0 z.1) (hFin z.1),one_mul]

/-- Exact fibre density of an actual disintegrated physical side law.
The conditional normalization is retained-only, hence disappears from
every X and spare derivative of the logarithmic density. -/
theorem actual_kernel [StandardBorelSpace E] [Nonempty E]
    (μ : Measure A) [SFinite μ] (γ : Measure E) [SFinite γ]
    (f : A×E→ℝ≥0∞) (hf : Measurable f) (h0 : ∀ a,mass γ f a≠0) (hFin : ∀ a,mass γ f a≠⊤)
    (ν : Measure A) [IsProbabilityMeasure ν] (K : Kernel A E) [IsMarkovKernel K]
    (h : ν ⊗ₘ K = (μ.prod γ).withDensity f) :
    ν=μ.withDensity (mass γ f) ∧ ∀ᵐ a ∂ν,
      K a=γ.withDensity (fun y=>(mass γ f a)⁻¹*f (a,y)) := by
  let J := fibre γ f
  let : IsMarkovKernel J := fibre_markov γ f hf h0 hFin
  have hE : ν ⊗ₘ K = (μ.withDensity (mass γ f)) ⊗ₘ J := h.trans (disintegration_identity μ γ f hf h0 hFin)
  let σ := μ.withDensity (mass γ f)
  have hs : σ = ν := by
    have h' := congrArg Measure.fst hE.symm
    have hsFinite : SFinite σ := by infer_instance
    simpa only [Measure.fst_compProd] using h'
  change ν=σ ∧ _
  refine ⟨hs.symm,?_⟩
  change ν ⊗ₘ K = σ ⊗ₘ J at hE
  rw [hs] at hE
  have h1 := ProbabilityTheory.condKernel_compProd ν K
  have hE2 : ν ⊗ₘ K = (ν ⊗ₘ K).fst ⊗ₘ J := by simpa only [Measure.fst_compProd] using hE
  have h2 : ∀ᵐ a ∂ν, J a = (ν ⊗ₘ K).condKernel a := by
    simpa only [Measure.fst_compProd] using (ProbabilityTheory.eq_condKernel_of_measure_eq_compProd J hE2)
  filter_upwards [h1,h2] with a hKa hJa
  exact hKa.symm.trans (hJa.symm.trans (fibre_apply γ f hf a))
end
end ColdStartV13.V0808GainSameLawFibre

namespace ColdStartV13.V0808GainSameLawFibreScale
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.V0808GainSameLawFibre
noncomputable section
set_option maxHeartbeats 600000

theorem cancel_factor {a z : ℝ≥0∞} (ha : a≠0) (hA : a≠⊤) (hz : z≠0) (hZ : z≠⊤) (f : ℝ≥0∞) :
    (a*z)⁻¹*(a*f)=z⁻¹*f := by
  have he : a*f=(a*z)*(z⁻¹*f) := by
    rw [mul_assoc a z,←mul_assoc z,ENNReal.mul_inv_cancel hz hZ,one_mul]
  conv_lhs => rw [he,←mul_assoc,ENNReal.inv_mul_cancel (mul_ne_zero ha hz) (ENNReal.mul_ne_top hA hZ),one_mul]

/-- A positive finite density factor depending solely on retained data
does not alter the genuine normalized spare kernel. -/
theorem factor {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (γ : Measure E) [SFinite γ] (f g : A×E→ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (a : A) (c : ℝ≥0∞) (hc : c≠0) (hC : c≠⊤)
    (h0 : mass γ f a≠0) (hFin : mass γ f a≠⊤)
    (h : ∀ y,g (a,y)=c*f (a,y)) :
    fibre γ g a = fibre γ f a := by
  have hM : mass γ g a=c*mass γ f a := by
    unfold mass
    simp_rw [h]
    exact lintegral_const_mul _ (hf.comp measurable_prodMk_left)
  rw [fibre_apply γ g hg a,fibre_apply γ f hf a,hM]
  congr 1
  funext y
  rw [h,cancel_factor hc hC h0 hFin]
end
end ColdStartV13.V0808GainSameLawFibreScale

namespace ColdStartV13.V0808GainSameLawObservation
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitParametricRetainedMap
open ColdStartV13.VisitMomentumRegression ColdStartV13.RetainedWarmLikelihood
open scoped MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 800000
variable {A : Type*} [MeasurableSpace A] {d : ℕ}

def observeKernel (P : Kernel A (Space d)) (β : ℝ) : Kernel A (Space d) :=
  retainingMap (P.prod (Kernel.const A (stdGaussian (Space d))))
    (fun z : A×(Space d×Space d)=>β • z.2.1+Real.sqrt (1-β^2) • z.2.2)

theorem observeKernel_apply (P : Kernel A (Space d)) [IsMarkovKernel P] (β : ℝ) (a : A) :
    observeKernel P β a=retainedLaw (P a) β := by
  have hm : Measurable (fun z : A×(Space d×Space d)=>β • z.2.1+Real.sqrt (1-β^2) • z.2.2) := by fun_prop
  rw [observeKernel,retainingMap_apply _ hm,Kernel.prod_apply,Kernel.const_apply]
  rfl

theorem observeKernel_markov (P : Kernel A (Space d)) [IsMarkovKernel P] (β : ℝ) :
    IsMarkovKernel (observeKernel P β) := by
  unfold observeKernel
  exact retainingMap_markov _ (by fun_prop)

theorem actual_transport (ν : Measure A) [IsProbabilityMeasure ν]
    (K : Kernel A (Space d)) [IsMarkovKernel K] {c : ℝ} (hc : c<1) (m : A→Space d) (hm : Measurable m)
    (P : Kernel A (Space d)) [IsMarkovKernel P]
    (hP : ∀ᵐ a ∂ν, P a=sourceSparePrior K (fun _=>c) m a) (p : ℝ) :
    ν ⊗ₘ sourceSpareKernel K (fun _=>c) m p = ν ⊗ₘ observeKernel P (absoluteGain c p) := by
  let : IsMarkovKernel (sourceSpareKernel K (fun _=>c) m p) := sourceSpareKernel_markov K measurable_const hm p
  let : IsMarkovKernel (observeKernel P (absoluteGain c p)) := observeKernel_markov P _
  let : IsMarkovKernel (sourceSparePrior K (fun _=>c) m) := sourceSparePrior_markov K measurable_const hm
  apply Measure.compProd_congr
  filter_upwards [hP] with a ha
  rw [sourceSpareKernel_apply K (c:=fun _=>c) measurable_const hm p a hc,
    observeKernel_apply,physical_law_is_absolute_observation,ha]
  rfl

end
end ColdStartV13.V0808GainSameLawObservation

namespace ColdStartV13.V0808GainSameLawSplit
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitPhysicalSourceKernels (sourceSparePrior sourceSparePrior_markov sourceSpareKernel)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.V0808GainSameLawFibre (mass fibre fibre_apply fibre_markov actual_kernel)
open ColdStartV13.V0808GainSameLawFibreScale (factor)
open ColdStartV13.V0808GainSameLawObservation (observeKernel actual_transport)
noncomputable section
variable {A : Type*} [MeasurableSpace A] {d : ℕ}
local notation "X" => Space d

/-- The same pure-unit Haar marginal and native source select the
normalized fibre of q, even when the literal raw joint Haar density g
has a retained-only positive factor. The output is an exact same-law
split at every actual finite precision. Neither hUnit nor hFinite
allows a comparison-length law or an independently chosen prior. -/
theorem actual (ν : Measure A) [IsProbabilityMeasure ν]
    (K : Kernel A X) [IsMarkovKernel K] {c : ℝ} (hc : c<1)
    (m : A→X) (hm : Measurable m) (μ : Measure A) [SFinite μ]
    (U : Measure (A×X)) (F : ℝ→Measure (A×X))
    (q g : A×X→ℝ≥0∞) (hq : Measurable q) (hg : Measurable g)
    (w : A→ℝ≥0∞) (hw₀ : ∀a,w a≠0) (hwFin : ∀a,w a≠⊤)
    (hFactor : ∀ a y,g (a,y)=w a*q (a,y))
    (hq₀ : ∀a,mass volume q a≠0) (hqFin : ∀a,mass volume q a≠⊤)
    (hUnit : U=ν ⊗ₘ sourceSparePrior K (fun _=>c) m)
    (hHaar : U=(μ.prod volume).withDensity g)
    (hFinite : ∀p≥10,F p=ν ⊗ₘ sourceSpareKernel K (fun _=>c) m p) :
    let P := fibre volume q
    IsMarkovKernel P ∧ ν=μ.withDensity (mass volume g) ∧
      (∀ᵐ a ∂ν,P a=sourceSparePrior K (fun _=>c) m a) ∧
      ∀p≥10,F p=ν ⊗ₘ observeKernel P (absoluteGain c p) := by
  intro P
  let T := sourceSparePrior K (fun _=>c) m
  let : IsMarkovKernel T := sourceSparePrior_markov K measurable_const hm
  let : IsMarkovKernel P := fibre_markov volume q hq hq₀ hqFin
  have hMass (a : A) : mass volume g a=w a*mass volume q a := by
    unfold mass
    simp_rw [hFactor a]
    exact lintegral_const_mul _ (hq.comp measurable_prodMk_left)
  have hg₀ (a : A) : mass volume g a≠0 := by
    rw [hMass]
    exact mul_ne_zero (hw₀ a) (hq₀ a)
  have hgFin (a : A) : mass volume g a≠⊤ := by
    rw [hMass]
    exact ENNReal.mul_ne_top (hwFin a) (hqFin a)
  obtain ⟨hν,hT⟩ := actual_kernel μ volume g hg hg₀ hgFin ν T (hUnit.symm.trans hHaar)
  have hP : ∀ᵐ a ∂ν,P a=T a := by
    filter_upwards [hT] with a ha
    rw [←fibre_apply volume g hg a] at ha
    exact (ha.trans (factor volume q g hq hg a (w a) (hw₀ a) (hwFin a)
      (hq₀ a) (hqFin a) (hFactor a))).symm
  refine ⟨inferInstance,hν,hP,fun p hp=>?_⟩
  exact (hFinite p hp).trans (actual_transport ν K hc m hm P hP p)

end
end ColdStartV13.V0808GainSameLawSplit
#assert_standard_axioms ColdStartV13.V0808GainSameLawFibre.actual_kernel
#assert_standard_axioms ColdStartV13.V0808GainSameLawObservation.actual_transport
#assert_standard_axioms ColdStartV13.V0808GainSameLawSplit.actual
#print axioms ColdStartV13.V0808GainSameLawSplit.actual
