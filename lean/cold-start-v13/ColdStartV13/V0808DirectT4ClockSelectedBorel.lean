import ColdStartV13.V0808DirectT4ClockLowerCarrierJets
import ColdStartV13.VisitClockPositionEnvelope

/-! The original selected Bochner block and its genuine spatial derivative
are jointly Borel on the original erased carrier. Off that carrier,
spatial differentiation is performed on the checked canonical retraction. -/
namespace ColdStartV13.V0808DirectT4ClockSelectedBorel
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ContDiff Topology
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitClockPositionEnvelope (clock_position_envelope_of_polynomial)
open ColdStartV13.VisitPositionClockMarker
  (selectedBlock retainedBlock momentumSlot lowerMomentum selectedBlock_hasFDerivAt)
open ColdStartV13.VisitDerivativeBump (bumpLaw bumpLaw_subprobability)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedT4NativeQ (w retained_mass_bounds)
open ColdStartV13.V0808DirectT4ClockLowerCarrierJets (W exact_same)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => X×X
local notation "Op" => X→L[ℝ]X

def T (D : Inputs d) (E : D.Ambient≃D.Ambient) (t a v : ℝ)
    (χ : ℝ→ℝ) (r : D.Erased×X) (x : X) : Op :=
  selectedBlock (fun p=>W D E t (p,r.1)) D.retainedMass a v χ r.2 x

theorem at_carrier (D : Inputs d) (E : D.Ambient≃D.Ambient) (t a v : ℝ)
    (χ : ℝ→ℝ) (b : D.Erased) (hb : peek D.spare ((0:X),b)=0) (o : X) :
    T D E t a v χ (b,o)=selectedBlock (w D E t b) D.retainedMass a v χ o := by
  unfold T
  rw [funext (fun p=>exact_same D E t p b hb)]

private theorem probe_measurable {A : Type*} [MeasurableSpace A] (c v : ℝ) :
    Measurable (fun r : ((A×X)×X)×(ℝ×X) =>
      ((r.2.1,r.1.1.1),(r.1.2,lowerMomentum c v r.2.1 r.1.1.2 r.2.2))) := by
  have hNew : Measurable (fun r : ((A×X)×X)×(ℝ×X) =>
      lowerMomentum c v r.2.1 r.1.1.2 r.2.2) := by
    unfold lowerMomentum OUGradientBudget.observedPair OUIntegratedMark.clock
      VisitMomentumClock.ouPrecisionClock VisitSparePrecisionSpeed.spareLogGain
      VisitSparePrecisionSpeed.spareVariance
    fun_prop
  exact (measurable_snd.fst.prodMk measurable_fst.fst.fst).prodMk (measurable_fst.snd.prodMk hNew)

private theorem local_polynomial (D : ℝ) (hD : 0≤D) (n : ℕ) (x y o : X)
    (hy : y ∈ Metric.ball x 1) :
    D*(1+‖(y,o)‖)^n ≤ (D*(2+‖x‖)^n)*(1+‖o‖)^n := by
  have hy₀ := Metric.mem_ball.mp hy
  rw [dist_eq_norm] at hy₀
  have hyA : ‖y‖ ≤ ‖y-x‖+‖x‖ := by simpa only [sub_add_cancel] using norm_add_le (y-x) x
  have hy₁ : ‖y‖ ≤ 1+‖x‖ := by linarith
  have hyz : ‖(y,o)‖ ≤ (1+‖x‖)+‖o‖ := by
    rw [Prod.norm_def,max_le_iff]
    exact ⟨hy₁.trans (le_add_of_nonneg_right (norm_nonneg _)),le_add_of_nonneg_left (by positivity)⟩
  have hh : 1+‖(y,o)‖ ≤ (2+‖x‖)*(1+‖o‖) := by
    nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg o),norm_nonneg o]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh n) hD
  rw [mul_pow] at h
  exact h.trans_eq (by ring)

private theorem restrict_parameter {A S F : Type*} [MeasurableSpace A]
    [MeasurableSpace S] [MeasurableSpace F] (f : (ℝ×A)×S→F)
    (hf : Measurable f) (b : A) :
    Measurable (fun z : ℝ×S=>f ((z.1,b),z.2)) := by
  let read : ℝ×S→(ℝ×A)×S := fun z=>((z.1,b),z.2)
  have hRead : Measurable read := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  exact hf.comp hRead

set_option maxHeartbeats 1500000 in
private theorem integral_measurable {A : Type*} [MeasurableSpace A]
    (g : (ℝ×A)→Z→X) (c a v : ℝ) (χ : ℝ→ℝ) (hχ : ∀ p,χ p≤1)
    (hOne : Measurable (fun q : (ℝ×A)×Z=>fderiv ℝ (g q.1) q.2)) :
    Measurable (fun r : (A×X)×X=>selectedBlock (fun p=>g (p,r.1.1)) c a v χ r.1.2 r.2) := by
  let ζ := bumpLaw a χ
  let Γ := stdGaussian X
  let μ := ζ.prod Γ
  let : IsFiniteMeasure ζ := (bumpLaw_subprobability a χ hχ).1
  let F : ((A×X)×X)×(ℝ×X)→Op := fun r=>
    retainedBlock (fun p=>g (p,r.1.1.1)) c v r.1.1.2 r.1.2 r.2
  let r : ((A×X)×X)×(ℝ×X)→(ℝ×A)×Z := fun q=>
    ((q.2.1,q.1.1.1),(q.1.2,lowerMomentum c v q.2.1 q.1.1.2 q.2.2))
  have hr : Measurable r := probe_measurable (d:=d) (A:=A) c v
  have hF₀ : Measurable (fun q=>fderiv ℝ (g (r q).1) (r q).2) := hOne.comp hr
  have hF : Measurable F := (momentumSlot (I:=Fin d)).continuous.measurable.comp hF₀
  exact (hF.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable

set_option maxHeartbeats 1600000 in
private theorem selected_differentiable (g : ℝ→Z→X) {c a v : ℝ}
    (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (χ : ℝ→ℝ) (hχ : ∀ p,χ p≤1) (o : X)
    (hC : ∀ p,ContDiff ℝ 2 (g p))
    (h1 : Measurable (fun q : ℝ×Z=>fderiv ℝ (g q.1) q.2))
    (h2 : Measurable (fun q : ℝ×Z=>fderiv ℝ (fderiv ℝ (g q.1)) q.2))
    {B : ℝ} (hB : 0≤B) (n : ℕ)
    (hG : ∀ p z, ‖fderiv ℝ (g p) z‖≤B*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (g p)) z‖≤B*(1+‖z‖)^n) :
    Differentiable ℝ (selectedBlock g c a v χ o) := by
  have hCae : ∀ᵐ p ∂bumpLaw a χ,ContDiff ℝ 2 (g p) := ae_of_all _ hC
  intro x
  have hEnv := clock_position_envelope_of_polynomial g hc hc' ha hv χ hχ
    (fun p _=>hC p) h1 h2 x o
    (s:=Metric.ball x 1) (Metric.ball_mem_nhds _ zero_lt_one)
    (C:=B*(2+‖x‖)^n) (by positivity) n (by
      intro x' hx p _ z
      have h := local_polynomial B hB n x x' z hx
      exact ⟨(hG p (x',z)).1.trans h,(hG p (x',z)).2.trans h⟩)
  exact (selectedBlock_hasFDerivAt g c a v χ x o hCae hEnv).2.2.differentiableAt

set_option maxHeartbeats 1800000 in
theorem actual_with_smooth (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    (E : D.Ambient≃D.Ambient) {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) (χ : ℝ→ℝ) (hχ : ∀ p,χ p≤1) :
    (Measurable (Function.uncurry (T D E t a v χ)) ∧
      Measurable (fun r : (D.Erased×X)×X=>fderiv ℝ (T D E t a v χ r.1) r.2)
    ) ∧ ∀ r : D.Erased×X, Differentiable ℝ (T D E t a v χ r) := by
  let A := D.Erased
  let Y := A×X
  let g : (ℝ×A)→Z→X := W D E t
  let c := D.retainedMass
  let clock : Y→X→Op := T D E t a v χ
  let G₁ : (ℝ×A)×Z→Z→L[ℝ]X := fun q=>fderiv ℝ (g q.1) q.2
  let G₂ : (ℝ×A)×Z→Z→L[ℝ](Z→L[ℝ]X) := fun q=>fderiv ℝ (fderiv ℝ (g q.1)) q.2
  obtain ⟨_,_,hOne,hTwo⟩ :=
    V0808DirectT4ClockLowerCarrierJets.actual D hξ hpaths E (t:=t) ht he hE hEi
  have hOne' : Measurable G₁ := hOne
  have hTwo' : Measurable G₂ := hTwo
  have hT : Measurable (Function.uncurry clock) :=
    integral_measurable (A:=A) g c a v χ hχ hOne'
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  have hDer (r : Y) : Differentiable ℝ (clock r) := by
    let f := fun p=>g (p,r.1)
    obtain ⟨B,hB,n,hFull⟩ := V0808DirectT4ClockLowerCarrierJets.growth D hξ hpaths E ht he r.1
    have hC (p : ℝ) : ContDiff ℝ 2 (f p) := (hFull p).1
    have h1 : Measurable (fun q : ℝ×Z=>fderiv ℝ (f q.1) q.2) :=
      restrict_parameter (A:=A) (S:=Z) G₁ hOne' r.1
    have h2 : Measurable (fun q : ℝ×Z=>fderiv ℝ (fderiv ℝ (f q.1)) q.2) :=
      restrict_parameter (A:=A) (S:=Z) G₂ hTwo' r.1
    have hG (p : ℝ) (z : Z) : ‖fderiv ℝ (f p) z‖≤B*(1+‖z‖)^n ∧
        ‖fderiv ℝ (fderiv ℝ (f p)) z‖≤B*(1+‖z‖)^n := ((hFull p).2 z).2
    exact selected_differentiable f hc hc' ha hv χ hχ r.2 hC h1 h2 hB n hG
  have hT₁ : Measurable (fun r : Y×X=>fderiv ℝ (clock r.1) r.2) :=
    V0808BorelSpatialJets.fderiv_joint (A:=Y) (E:=X) (F:=Op) clock hT hDer
  exact ⟨⟨hT,hT₁⟩,hDer⟩

theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    (E : D.Ambient≃D.Ambient) {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) (χ : ℝ→ℝ) (hχ : ∀ p,χ p≤1) :
    Measurable (Function.uncurry (T D E t a v χ)) ∧
      Measurable (fun r : (D.Erased×X)×X=>fderiv ℝ (T D E t a v χ r.1) r.2) :=
  (actual_with_smooth D hξ hpaths E ht ha hv he hE hEi χ hχ).1

end
end ColdStartV13.V0808DirectT4ClockSelectedBorel

#assert_standard_axioms ColdStartV13.V0808DirectT4ClockSelectedBorel.at_carrier
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockSelectedBorel.actual
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockSelectedBorel.actual_with_smooth
