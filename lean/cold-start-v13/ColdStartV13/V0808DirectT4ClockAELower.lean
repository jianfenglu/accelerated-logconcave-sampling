import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitActualWindowBesselPriceInputs
import ColdStartV13.VisitClockPositionEnvelope

/-! Use everywhere-regular physical lower spatial slices to obtain the
weighted H/clock integrability ports for the canonical likelihood. Equal
spatial functions at a.e. precision have the same derivatives. No
conull set of erased arrays shared by uncountably many p is needed. -/
namespace ColdStartV13.V0808DirectT4ClockAELower
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal ContDiff Topology
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitPositionClockOUPrice (mixedEnergy)
open ColdStartV13.VisitPositionClockMarker (retainedBlock selectedBlock localClockJet positionEnvelope)
open ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitDerivativeBump (bumpLaw)
open ColdStartV13.VisitPositionBesselMark (marks)
open ColdStartV13.VisitRetainedDerivativeBudget (readDerivative)
open ColdStartV13.VisitDerivativeWindowBudget (windowDerivative)
open ColdStartV13.VisitActualWindowBesselPriceInputs (actual_window_bessel_price_inputs)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
noncomputable section
set_option maxHeartbeats 1200000
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => X×X
local notation "Op" => X→L[ℝ]X
local notation "Mark" => I ⊕ (I×I)
local notation "Γ" => stdGaussian X

theorem bump_of_ae {P : ℝ→Prop} (a : ℝ) (χ : ℝ→ℝ)
    (h : ∀ᵐ p ∂volume.restrict (Icc a (a+1)),P p) : ∀ᵐ p ∂bumpLaw a χ,P p :=
  (withDensity_absolutelyContinuous _ _).ae_le h

omit [DecidableEq I] in
theorem envelope_same_ae (μ : Measure (ℝ×X)) (R₀ R : X→ℝ×X→Op) (x : X)
    (h : ∀ᵐ q ∂μ,∀ y,R₀ y q=R y q) (he : positionEnvelope μ R₀ x) :
    positionEnvelope μ R x := by
  obtain ⟨s,b,hs,hM,hI,hD,hB,hDom⟩ := he
  have hR (y : X) : R₀ y=ᵐ[μ] R y := h.mono (fun _ hz=>hz y)
  have hDer (y : X) : (fun q=>fderiv ℝ (fun z=>R₀ z q) y)=ᵐ[μ]
      (fun q=>fderiv ℝ (fun z=>R z q) y) :=
    h.mono (fun _ hq=>congrArg (fun f : X→Op=>fderiv ℝ f y) (funext hq))
  refine ⟨s,b,hs,hM.mono (fun y hy=>hy.congr (hR y)),hI.congr (hR x),
    hD.congr (hDer x),hB,?_⟩
  filter_upwards [hDom,h] with q hd hq y hy
  rw [←(funext hq : (fun z=>R₀ z q)=(fun z=>R z q))]
  exact hd y hy

omit [DecidableEq I] in
theorem block_same_ae (w₀ w : ℝ→S→X) (c a v : ℝ) (χ : ℝ→ℝ) (o : X)
    (h : w₀=ᵐ[bumpLaw a χ] w) :
    ∀ᵐ q ∂(bumpLaw a χ).prod Γ,∀ x,retainedBlock w₀ c v o x q=retainedBlock w c v o x q := by
  have hF := (measurePreserving_fst (μ:=bumpLaw a χ) (ν:=Γ)).quasiMeasurePreserving.ae h
  filter_upwards [hF] with q hq x
  simp only [retainedBlock,hq]

omit [DecidableEq I] in
theorem selected_same_ae (w₀ w : ℝ→S→X) (c a v : ℝ) (χ : ℝ→ℝ)
    (h : w₀=ᵐ[bumpLaw a χ] w) (o : X) :
    selectedBlock w₀ c a v χ o=selectedBlock w c a v χ o := by
  funext x
  exact integral_congr_ae ((block_same_ae w₀ w c a v χ o h).mono (fun _ hq=>hq x))

omit [DecidableEq I] in
theorem local_jet_same_ae (w₀ w : ℝ→S→X) (c a v : ℝ) (χ : ℝ→ℝ)
    (h : w₀=ᵐ[bumpLaw a χ] w) (x o : X) :
    localClockJet w₀ c a v χ x o=localClockJet w c a v χ x o := by
  simp only [localClockJet,selected_same_ae w₀ w c a v χ h o]

theorem bessel_inputs_same_slices (μ : Measure S) [IsProbabilityMeasure μ] (hμ : HasMoment μ)
    {c a v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (χ : ℝ→ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)
    (M : X → X →L[ℝ] X) (hM : Continuous M) (G G₀ : ℝ → S → ℝ)
    (hSame : G =ᵐ[volume.restrict (Icc a (a+1))] G₀)
    (hG₀ : ∀ p ∈ Icc a (a+1), ContDiff ℝ 2 (G₀ p))
    (nM nW : ℕ) {CM CW : ℝ} (hCM : 0≤CM) (hCW : 0≤CW)
    (hMG : ∀ x, ‖M x‖≤CM*(1+‖x‖)^nM) :
    let w := fun p => momScore (G p)
    let t := ouPrecisionClock c v
    let B := bumpLaw a χ
    let ρ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let H := fun p => ∫ o, ‖M o.1 (w p o)‖^2 ∂retainedLower μ (t p)
    let Q := fun p => ∫ o, mixedEnergy (G p) o ∂retainedLower μ (t p)
    let w₀ := fun p=>momScore (G₀ p)
    (∀ p ∈ Icc a (a+1), ContDiff ℝ 2 (w₀ p)) →
    Measurable (fun q : ℝ×S => w₀ q.1 q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (w₀ q.1) q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w₀ q.1)) q.2) →
    (∀ p∈Icc a (a+1), ∀ z : S, ‖w₀ p z‖≤CW*(1+‖z‖)^nW ∧
      ‖fderiv ℝ (w₀ p) z‖≤CW*(1+‖z‖)^nW ∧
      ‖fderiv ℝ (fderiv ℝ (w₀ p)) z‖≤CW*(1+‖z‖)^nW) →
    (∀ᵐ p ∂ρ, Integrable (mixedEnergy (G p)) (retainedLower μ (t p))) ∧
    (∀ᵐ p ∂B, ∀ j, MemLp (marks M w p j) 2 (retainedLower μ (t p))) ∧
    (∀ᵐ p ∂B, ∀ j i, Integrable (fun z : S×X =>
      readDerivative (marks M w p) j i (retainedRead (t p) z)) (μ.prod Γ)) ∧
    (∀ k : Mark×I, MemLp (fun q : ℝ×S => windowDerivative (marks M w) c v q.1 k q.2) 2
      (B.prod μ)) ∧
    Integrable (fun p => ∫ o, ‖M o.1 (w p o)‖^2+mixedEnergy (G p) o
      ∂retainedLower μ (t p)) B ∧
    Integrable (fun p => χ p*H p) ρ ∧ Integrable (fun p => χ p*Q p) ρ := by
  intro w t B ρ H Q w₀ hW h0 h1 h2 hWG
  obtain ⟨hQF,hN,hD,hK,hI,hH,hQ⟩ := actual_window_bessel_price_inputs μ hμ
    hc₀ hc₁ ha hv χ hχM hχ M hM G₀ hG₀ nM nW hCM hCW hMG hW h0 h1 h2 hWG
  have hb : G=ᵐ[B] G₀ := bump_of_ae a χ hSame
  have hm (p : ℝ) (hp : G p=G₀ p) : marks M w p=marks M w₀ p := by
    have hw : w p=w₀ p := congrArg momScore hp
    funext j z
    rcases j with i | ⟨j,i⟩ <;> simp only [marks,hw]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · filter_upwards [hQF,hSame] with p h hp
    rw [hp]
    exact h
  · filter_upwards [hN,hb] with p h hp
    rw [hm p hp]
    exact h
  · filter_upwards [hD,hb] with p h hp
    rw [hm p hp]
    exact h
  · intro k
    apply (hK k).ae_eq
    have hProd := (measurePreserving_fst (μ:=B) (ν:=μ)).quasiMeasurePreserving.ae hb
    filter_upwards [hProd] with q hp
    simp only [windowDerivative,hm q.1 hp]
    rfl
  · apply hI.congr
    filter_upwards [hb] with p hp
    change (∫ z,‖M z.1 (momScore (G₀ p) z)‖^2+mixedEnergy (G₀ p) z
        ∂retainedLower μ (t p))=_
    rw [←hp]
  · apply hH.congr
    filter_upwards [hSame] with p hp
    change χ p*(∫ z,‖M z.1 (momScore (G₀ p) z)‖^2 ∂retainedLower μ (t p))=_
    rw [←hp]
  · apply hQ.congr
    filter_upwards [hSame] with p hp
    change χ p*(∫ z,mixedEnergy (G₀ p) z ∂retainedLower μ (t p))=_
    rw [←hp]

end
end ColdStartV13.V0808DirectT4ClockAELower
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockAELower.envelope_same_ae
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockAELower.selected_same_ae
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockAELower.local_jet_same_ae
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockAELower.bessel_inputs_same_slices
#print axioms ColdStartV13.V0808DirectT4ClockAELower.bessel_inputs_same_slices
