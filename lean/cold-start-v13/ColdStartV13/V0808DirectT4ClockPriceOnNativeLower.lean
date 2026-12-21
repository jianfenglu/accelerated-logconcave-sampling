import ColdStartV13.V0808DirectT4ClockLowerNativeGrowth
import ColdStartV13.V0808DirectT4ClockPriceAE
import ColdStartV13.V0808DirectT4ClockPhysicalDensity

/-! The literal lower H inputs now enter the checked numeric clock
receiver. This is a fixed genuine side: only the already separate upper
Haar density and upper score/root bounds remain explicit parameters. -/
namespace ColdStartV13.V0808DirectT4ClockPriceOnNativeLower
open Set Filter MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitPositionAugmentedHessian (hNRoot)
open ColdStartV13.VisitPositionClockMarker (selectedBlock localClockJet)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitMomentumCurvatureContraction (weightedScore)
open ColdStartV13.VisitRetainedPositionScore (upperPositionScore)
open ColdStartV13.VisitActualGaussianScoreEnvelope (stdDensity)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitMomentumRegression (absoluteGain physical_noise_lower)
open ColdStartV13.VisitMomentumSemigroup (physical_gain_positive)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe observe_apply)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare)
open ColdStartV13.V0808MixedT4NativeQ (w retained_mass_bounds)
open ColdStartV13.V0808DirectT4ClockPhysicalDensity (prior retainedA)
open ColdStartV13.V0808DirectT4ClockLowerNativeBorel (G log_C2 first_jets_borel)
open ColdStartV13.V0808DirectT4ClockLowerNativeGrowth (fixed_side)
open ColdStartV13.V0808DirectT4ClockLowerScoreCore (borel_jets)
noncomputable section
variable {d : ℕ} {K : Type*} [Fintype K]
local notation "X" => Space d
local notation "Z" => X × X

private theorem enlarge {S : Type*} [SeminormedAddCommGroup S] (x : S)
    {C D : ℝ} {n m : ℕ} (hD : 0≤D) (hC : C≤D) (hN : n≤m) :
    C*(1+‖x‖)^n≤D*(1+‖x‖)^m := by
  have hP : (1:ℝ)≤1+‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  exact mul_le_mul hC (pow_le_pow_right₀ hP hN) (by positivity) hD

private theorem restrict_side_borel {P S F : Type*} [MeasurableSpace P] [MeasurableSpace S]
    [MeasurableSpace F] (W : (ℝ×P)→S→F) (hW : Measurable (Function.uncurry W)) (b : P) :
    Measurable (fun z : ℝ×S=>W (z.1,b) z.2) := by
  let r : ℝ×S→(ℝ×P)×S := fun z=>((z.1,b),z.2)
  have hr : Measurable r := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  exact hW.comp hr

private structure SideJets (W : ℝ→Z→X) : Prop where
  smooth : ∀ p,ContDiff ℝ 2 (W p)
  borel : Measurable (fun z : ℝ×Z=>W z.1 z.2)
  first : Measurable (fun z : ℝ×Z=>fderiv ℝ (W z.1) z.2)
  second : Measurable (fun z : ℝ×Z=>fderiv ℝ (fderiv ℝ (W z.1)) z.2)

set_option maxHeartbeats 1300000 in
private theorem side_jets (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    (E : D.Ambient≃D.Ambient) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm)
    (b : D.Erased) (hC : ∀ p,ContDiff ℝ 2 (w D E t b p)) :
    SideJets (w D E t b) := by
  let W : (ℝ×D.Erased)→Z→X := fun q=>w D E t q.2 q.1
  have hWB : Measurable (Function.uncurry W) :=
    (first_jets_borel D hξ hpaths E (t:=t) ht he hE hEi).1
  have hMeas : Measurable (fun q : ℝ×Z=>w D E t b q.1 q.2) :=
    restrict_side_borel W hWB b
  obtain ⟨hD,hDD⟩ := borel_jets (A:=ℝ) (I:=Fin d) (w D E t b) hMeas hC
  exact ⟨hC,hMeas,hD,hDD⟩

set_option maxHeartbeats 1300000 in
private theorem grown_side (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    (E : D.Ambient≃D.Ambient) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm)
    (b : D.Erased) (hb : peek D.spare ((0:X),b)=0) :
    ∃ B : ℝ, 0≤B ∧ ∃ n : ℕ, SideJets (w D E t b) ∧ ∀ (p : ℝ) (z : Z),
      ‖w D E t b p z‖≤B*(1+‖z‖)^n ∧
      ‖fderiv ℝ (w D E t b p) z‖≤B*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (w D E t b p)) z‖≤B*(1+‖z‖)^n := by
  obtain ⟨B,hB,n,h⟩ := fixed_side D hξ hpaths E ht he b hb
  exact ⟨B,hB,n,side_jets D hξ hpaths E ht he hE hEi b (fun p=>(h p).1),fun p=>(h p).2⟩

set_option maxHeartbeats 2100000 in
theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (hE : ContDiff ℝ 3 E)
    (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v)
    (b : D.Erased) (hbCarrier : peek D.spare ((0:X),b)=0)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (N : X→V K→L[ℝ]X) (hN : ContDiff ℝ 1 N)
    (χ : ℝ→ℝ) (hχM : Measurable χ) (hχ : ∀p,0≤χ p ∧ χ p≤1)
    (q : Z→ℝ≥0∞) {decay C₀ : ℝ} (hDecay : 0<decay) (hC₀ : 0≤C₀)
    (hTail : ∀ᵐ z ∂(volume : Measure X).prod volume,
      q z≤ENNReal.ofReal (C₀*Real.exp (-decay*‖z‖^2))) (n₀ : ℕ) {B₀ : ℝ} (hB₀ : 0≤B₀) :
    let c := D.retainedMass
    let β := absoluteGain c v
    let J := D.heatField t b
    let κ := prior D.spare rv.unitDensity b
    let κhi := observe κ β
    let A := retainedA D.spare rv.unitDensity b J
    let U := relativeJointLog κ A β
    let G₀ := fun p=>G D E t (p,b)
    let W := w D E t b
    let μ := ν ⊗ₘ κhi
    μ=((volume : Measure X).prod volume).withDensity q →
    (∀ z,q z=ENNReal.ofReal (Real.exp (-J z.1)*(stdDensity z.2*Real.exp (U z.1 z.2)))) →
    (hJ : ContDiff ℝ 2 J) →
    (∀ x z,0≤fderiv ℝ (fderiv ℝ J) x z z) →
    (∀ x,‖fderiv ℝ (fderiv ℝ J) x‖≤B₀*(1+‖x‖)^n₀) →
    (∀ x i,‖fderiv ℝ N x (std i)‖≤B₀*(1+‖x‖)^n₀) →
    ContDiff ℝ 2 (Function.uncurry U) →
    (∀ z,‖fderiv ℝ (Function.uncurry U) z‖≤B₀*(1+‖z‖)^n₀) →
    ((fun p=>Function.uncurry (relativeJointLog κ A (Real.exp (-ouPrecisionClock c v p)*β)))
      =ᵐ[(volume : Measure ℝ).restrict (Icc a (a+1))] G₀) →
    let M := hNRoot J hJ N
    let H := fun z : Z=>hsSq (std (I:=Fin d))
      ((M z.1).comp (selectedBlock W c a v χ z.2 z.1))+localClockJet W c a v χ z.1 z.2
    Integrable H μ ∧ (∫ z,H z ∂μ)≤(4*v^2)*
      ((∫ z,‖weightedScore (κ z.1) (M z.1) β z.2‖^2 ∂μ)+
        4*v^2*(∫ z,‖upperPositionScore U z.1 z.2‖^2 ∂μ)) := by
  intro c β J κ κhi A U G₀ W μ hμ hDen hJ hPSD hJ₂ hDN hU hDU hSame M H
  let : IsMarkovKernel (unitSpare D.spare rv.unitDensity) := rv.unitSpareMarkov
  let : IsMarkovKernel κ := by unfold κ prior; infer_instance
  let : IsMarkovKernel κhi := by unfold κhi; infer_instance
  have hHi (x : X) : κhi x=RetainedWarmLikelihood.retainedLaw (κ x) β := observe_apply κ β x
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  have hv₀ : 10≤v := by linarith only [ha,hv.1]
  have hβp : 0<β := physical_gain_positive hc hc' hv₀
  have hβsq : β^2<1 := by
    have hV : 0<v := by linarith only [hv₀]
    exact sub_pos.mp ((show 0<1/(2*v) by positivity).trans_le (physical_noise_lower hc hc' hv₀))
  obtain ⟨B₁,hB₁,n₁,hJets,hW⟩ := grown_side D hξ hpaths E ht he hE hEi b hbCarrier
  let B := B₀+B₁
  let n := max n₀ n₁
  have hB : 0≤B := add_nonneg hB₀ hB₁
  have h0B : B₀≤B := le_add_of_nonneg_right hB₁
  have h1B : B₁≤B := le_add_of_nonneg_left hB₀
  have h0N : n₀≤n := le_max_left _ _
  have h1N : n₁≤n := le_max_right _ _
  have hG (p : ℝ) : ContDiff ℝ 2 (G₀ p) := log_C2 D hξ hpaths E ht he hE hEi (p,b)
  have hWG (p : ℝ) (z : Z) :
      ‖W p z‖≤B*(1+‖z‖)^n ∧ ‖fderiv ℝ (W p) z‖≤B*(1+‖z‖)^n ∧
        ‖fderiv ℝ (fderiv ℝ (W p)) z‖≤B*(1+‖z‖)^n := by
    have h := enlarge z hB h1B h1N
    obtain ⟨h₀,h₁,h₂⟩ := hW p z
    exact ⟨h₀.trans h,h₁.trans h,h₂.trans h⟩
  let R : X→ℝ := fun x=>Real.exp (-J x)
  have hR : Continuous R := Real.continuous_exp.comp hJ.continuous.neg
  have hR₀ (x : X) : 0<R x := Real.exp_pos _
  have hH₀ (x : X) : ‖fderiv ℝ (fderiv ℝ J) x‖≤B*(1+‖x‖)^n :=
    (hJ₂ x).trans (enlarge x hB h0B h0N)
  have hN₀ (x : X) (i : Fin d) : ‖fderiv ℝ N x (std i)‖≤B*(1+‖x‖)^n :=
    (hDN x i).trans (enlarge x hB h0B h0N)
  have hU₀ (z : Z) : ‖fderiv ℝ (Function.uncurry U) z‖≤B*(1+‖z‖)^n :=
    (hDU z).trans (enlarge z hB h0B h0N)
  let recv := V0808DirectT4ClockPriceAE.actual (I:=Fin d) (K:=K) ν κ κhi
    (c:=c) (a:=a) (v:=v) (β:=β) hc hc' ha hv hβp hβsq hHi
    J A hJ hPSD N hN χ hχM hχ R hR hR₀ q hμ hDecay hC₀ hTail n hB hH₀ hN₀ G₀
  have hGG : ∀ p∈Icc a (a+1),ContDiff ℝ 2 (G₀ p) := fun p _=>hG p
  have hWW : ∀ p∈Icc a (a+1),ContDiff ℝ 2 (W p) := fun p _=>hJets.smooth p
  have hW₀ : ∀ p∈Icc a (a+1),∀ z : Z,
      ‖W p z‖≤B*(1+‖z‖)^n ∧ ‖fderiv ℝ (W p) z‖≤B*(1+‖z‖)^n ∧
        ‖fderiv ℝ (fderiv ℝ (W p)) z‖≤B*(1+‖z‖)^n := fun p _=>hWG p
  have hPaid := recv hDen hU hU₀ hSame hGG hWW hJets.borel hJets.first hJets.second hW₀
  exact hPaid

end
end ColdStartV13.V0808DirectT4ClockPriceOnNativeLower
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockPriceOnNativeLower.actual
