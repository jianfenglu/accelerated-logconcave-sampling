import ColdStartV13.V0808MixedHeldNativeOUTransition
import ColdStartV13.V0808MixedHeldScheduledOU

/-! Keep the entire original retained state in the observed Gaussian
transition. The actual triple order is ((unchanged side,high spare),
low spare); its low marginal is the physical lower scheduled law. -/
namespace ColdStartV13.V0808MixedHeldNativeOUTriple
open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.V0808MixedHeldNativeOUTransition (trans transition_law OU_measurable)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitParametricRetainedMap (retainingMap retainingMap_apply retainingMap_markov)
open ColdStartV13.OUGradientBudget (observedPair)
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {A : Type*} [MeasurableSpace A]

def readPair (s : ℝ) (q : (A×X)×X) : X :=
  observedPair s (q.1.2,q.2)

theorem readPair_measurable (s : ℝ) : Measurable (readPair (A:=A) (X:=X) s) := by
  have h : Measurable (fun q : (A×X)×X=>(q.1.2,q.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  exact (OU_measurable (X:=X) s).comp h

def triple (s : ℝ) (q : (A×X)×X) : (A×X)×X := (q.1,readPair s q)

theorem triple_measurable (s : ℝ) : Measurable (triple (A:=A) (X:=X) s) :=
  measurable_fst.prodMk (readPair_measurable s)

def channel (s : ℝ) : Kernel (A×X) X :=
  retainingMap (Kernel.const (A×X) (stdGaussian X)) (readPair s)

instance channel_markov (s : ℝ) : IsMarkovKernel (channel (A:=A) (X:=X) s) := by
  unfold channel
  exact retainingMap_markov _ (readPair_measurable s)

theorem channel_apply {s : ℝ} (hs : 0<s) (q : A×X) :
    channel s q=(volume : Measure X).withDensity (trans s q.2) := by
  rw [channel,retainingMap_apply _ (readPair_measurable s),Kernel.const_apply]
  exact transition_law hs q.2

/-- No extra observation or change of retained law occurs. The
conditional law of the low spare given the full true high state is the
physical Haar channel. -/
theorem actual (μ : Measure (A×X)) [SFinite μ] (s : ℝ) :
    ((μ.prod (stdGaussian X)).map (triple s))=μ ⊗ₘ channel s := by
  apply Measure.ext_of_lintegral
  intro W hW
  have hTm : Measurable (triple (A:=A) (X:=X) s) := triple_measurable s
  have hm : Measurable (fun q : (A×X)×X=>W (triple s q)) := hW.comp hTm
  rw [lintegral_map hW hTm,lintegral_prod _ hm.aemeasurable,Measure.lintegral_compProd hW]
  apply lintegral_congr
  intro q
  have hRead : Measurable (fun g : X=>readPair s (q,g)) :=
    (readPair_measurable s).comp measurable_prodMk_left
  have hWq : Measurable (fun y : X=>W (q,y)) := hW.comp measurable_prodMk_left
  rw [channel,retainingMap_apply _ (readPair_measurable s),Kernel.const_apply,
    lintegral_map hWq hRead]
  rfl

def dropHigh (z : (A×X)×X) : A×X := (z.1.1,z.2)

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] in
theorem dropHigh_measurable : Measurable (dropHigh (A:=A) (X:=X)) :=
  measurable_fst.fst.prodMk measurable_snd

variable {d : ℕ}

/-- Keep the exact native auxiliary upper spare in the triple without
changing the low marginal already certified for the actual shared
retained unit law. -/
theorem shared (ν : Measure A) [IsProbabilityMeasure ν]
    (κ : Kernel A (VisitArrayConditioning.Space d)) [IsMarkovKernel κ]
    {c p v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (hp : 10≤p) (hpv : p≤v)
    (hs : 0<ouPrecisionClock c v p) :
    let s := ouPrecisionClock c v p
    let hi := ν ⊗ₘ observe κ (absoluteGain c v)
    let lo := ν ⊗ₘ observe κ (absoluteGain c p)
    (hi ⊗ₘ channel s).map dropHigh=lo := by
  intro s hi lo
  rw [←actual hi s,Measure.map_map dropHigh_measurable (triple_measurable s)]
  exact V0808MixedHeldScheduledOU.kernel_step ν κ hc hc' hp hpv hs.le

end
end ColdStartV13.V0808MixedHeldNativeOUTriple
#assert_standard_axioms ColdStartV13.V0808MixedHeldNativeOUTriple.channel_apply
#print axioms ColdStartV13.V0808MixedHeldNativeOUTriple.channel_apply
#assert_standard_axioms ColdStartV13.V0808MixedHeldNativeOUTriple.actual
#print axioms ColdStartV13.V0808MixedHeldNativeOUTriple.actual
#assert_standard_axioms ColdStartV13.V0808MixedHeldNativeOUTriple.shared
#print axioms ColdStartV13.V0808MixedHeldNativeOUTriple.shared
