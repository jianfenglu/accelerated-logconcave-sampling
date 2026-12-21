import ColdStartV13.VisitHardRawDivergence
import ColdStartV13.VisitHardDensityCorrection
import ColdStartV13.VisitHardAssocProjection

namespace ColdStartV13.VisitHardClosedIdentity
open MeasureTheory ProbabilityTheory Set Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionMixedScore ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitHardJointCorrection ColdStartV13.VisitHardRawDivergence
open ColdStartV13.VisitProjectedHardWindow ColdStartV13.VisitHardPolynomialInputs
open ColdStartV13.VisitHardSignedPosition ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitHardSourceWindow ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv)
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR)
open scoped MeasureTheory ProbabilityTheory Gradient RealInnerProductSpace Topology
noncomputable section
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 450000
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X

/-- Original raw density hypotheses for integration by parts. The high and
low laws and genuine relative log must agree; no projected derivative,
commutation, selected integral, or adjoint price is a field. -/
structure LowerData (μ : Measure S) (J G : X→ℝ) (L : ℝ→S→ℝ) (c a v : ℝ) : Prop where
  density : ∀p∈Icc a (a+1), retainedLower μ (ouPrecisionClock c v p) = lowerLaw J G (L p)
  tails : ∀p∈Icc a (a+1), ∃ b>0, ∃ C≥0, ∀ᵐ z ∂(volume : Measure S),
    exp (lowerLog J G (L p) z) ≤ C*exp (-b*‖z‖^2)
  logP : ∀p∈Icc a (a+1), Poly (fderiv ℝ (L p))
  wDM : Measurable (fun s : ℝ×S => fderiv ℝ (momScore (L s.1)) s.2)
  wDDM : Measurable (fun s : ℝ×S => fderiv ℝ (fderiv ℝ (momScore (L s.1))) s.2)
  jets : ∃D≥0, ∃ n : ℕ, ∀p∈Icc a (a+1), ∀z,
    ‖fderiv ℝ (momScore (L p)) z‖≤D*(1+‖z‖)^n ∧
    ‖fderiv ℝ (fderiv ℝ (momScore (L p))) z‖≤D*(1+‖z‖)^n

/-- Native signed derivative and upper e^{-J} divergence for the original
test, written as actual lower/upper integrals. -/
def hard (L : ℝ→S→ℝ) (N : X→Y→L[ℝ]X) (f : ℝ→S→Y) (p : ℝ) (z : S) :=
  ∑ i, ⟪fderiv ℝ (f p) z (slot i),
    fderiv ℝ (fun o => (N z.1).adjoint (momScore (L p) (z.1,o))) z.2 (std i)⟫_ℝ
def endpt (μ : Measure S) (J : X→ℝ) (N : X→Y→L[ℝ]X) (L : ℝ→S→ℝ)
    (F : S→Y) (c a v : ℝ) (χ : ℝ→ℝ) :=
  ∫ z, ⟪F z,localDiv (std (I:=I)) (gradient J)
    (sourceR N (selectedBlock (fun p => momScore (L p)) c a v χ z.2)) z.1⟫_ℝ ∂μ

theorem closed_identity (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X) [IsMarkovKernel κ]
    {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (χ : ℝ→ℝ) (hχ : ∀p,χ p≤1) (J G : X→ℝ) (hJ : C1Poly J) (hG : Differentiable ℝ G)
    (N : X→Y→L[ℝ]X) (hN : C1Poly N) (L : ℝ→S→ℝ) (f : ℝ→S→Y) (F : S→Y)
    (hf : ProjectedMark ν κ c a v F f) (hd : LowerData (ν ⊗ₘ κ) J G L c a v)
    (hP : ∀ p∈Icc a (a+1), Primitive (L p) (f p)) (hMom : HasMoment (ν ⊗ₘ κ)) :
    let μ := ν ⊗ₘ κ
    let low := fun p => retainedLower μ (ouPrecisionClock c v p)
    let pay := fun p => ∫ z, cross L N f (p,z) ∂low p
    let ρ := bumpLaw a χ
    Integrable pay ρ →
    (∫p, ∫z,hard L N f p z ∂low p ∂ρ) = endpt μ J N L F c a v χ - ∫p,pay p ∂ρ := by
  intro μ low pay ρ hB
  let w := fun p => momScore (L p)
  have hin : ∀ᵐ p ∂ρ,p∈Icc a (a+1) := bumpLaw_supported a χ
  obtain ⟨D,hD,n,hjet⟩ := hd.jets
  have hW : ∀p∈Icc a (a+1), ContDiff ℝ 2 (w p) := fun p hp => (hP p hp).wC
  have hK := raw_adjoint_pair μ hMom J N hJ hN w hc hc' ha hv χ hχ F hf.highL2 hW hd.wDM hd.wDDM n hD hjet
  have hE := VisitHardAssocProjection.raw_projection ν κ χ hχ F f hf (fun p hp => (hP p hp).fC.continuous)
  have hDiv (p : ℝ) (hp : p∈Icc a (a+1)) : StronglyMeasurable (lowerDiv J N w p) := by
    have eql : lowerDiv J N w p = observedJet J N w p := funext (observedJet_eq J N hN.1.differentiable_one w p (hW p hp))
    rw [eql]
    exact ((observedJet_meas J N hJ hN w hd.wDM hd.wDDM).comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
  have hA := VisitHardAdjointPairInt.projected_adjoint_pair_integrable μ J N w c a v χ hχ f F
    (hf.highL2.integrable (by norm_num)) hK (by
      filter_upwards [hin,hE] with p hp he
      exact ⟨hDiv p hp,(hP p hp).fC.continuous.stronglyMeasurable,he⟩)
  apply VisitSignedHardIdentity.signed_hard_window μ J G hJ hG L N hN f F (hf.highL2.integrable (by norm_num))
    c a v χ hχ _ _ hK _ hA hB
  · filter_upwards [hin] with p hp
    exact ⟨hd.density p hp,(hP p hp).logC,hd.logP p hp,hW p hp,
      ⟨D,hD,n,fun z => (hjet p hp z).1⟩,⟨D,hD,n,fun z => (hjet p hp z).2⟩,
      (hP p hp).fP,hd.tails p hp⟩
  · apply ae_of_all
    intro z
    apply VisitClockPositionEnvelope.clock_position_envelope_of_polynomial w hc hc' ha hv χ hχ
      hW hd.wDM hd.wDDM z.1 z.2 (Metric.ball_mem_nhds z.1 zero_lt_one) (C:=D*(2+‖z.1‖)^n) (by positivity) n
    intro x hx p hp o
    have hh := VisitActualUpperDensityInputs.local_polynomial D hD n z.1 x o hx
    exact ⟨((hjet p hp (x,o)).1).trans hh,((hjet p hp (x,o)).2).trans hh⟩
  · filter_upwards [hin,hE] with p hp he
    exact ⟨hDiv p hp,he⟩

open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.VisitRetainedPositionScore
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitScaledPrecisionGain
open ColdStartV13.VisitInterpolatedSelectedOperator ColdStartV13.VisitHardDensityCorrection
open ColdStartV13.VisitHardCorrectionWindow (jac)
open ColdStartV13.VisitActualGaussianScoreEnvelope (stdDensity)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open scoped ENNReal

theorem physical_moving_position (ν : Measure X) [IsProbabilityMeasure ν]
    (K₀ κ : Kernel X X) [IsMarkovKernel K₀] [IsMarkovKernel κ] (A : X→ℝ)
    {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (hHi : ∀x, κ x = retainedLaw (K₀ x) (absoluteGain c v))
    (χ : ℝ→ℝ) (hχ : ∀p, χ p≤1) (R : X→ℝ) (hR : Continuous R) (hRpos : ∀x, 0<R x)
    (q : S→ℝ≥0∞) (hμ : ν ⊗ₘ κ = ((volume : Measure X).prod volume).withDensity q)
    {b C : ℝ} (hb : 0<b) (hC : 0≤C)
    (hTail : ∀ᵐ z ∂(volume : Measure X).prod volume, q z≤ENNReal.ofReal (C*exp (-b*‖z‖^2)))
    (n : ℕ) {D : ℝ} (hD : 0≤D) (N : X→Y→L[ℝ]X) (hN : ∀x, ‖N x‖≤1)
    (hNc : Continuous N) (f : ℝ→S→Y) (F : S→Y) (hf : ProjectedMark ν κ c a v F f)
    (hfM : Measurable (Function.uncurry f)) (J Gref : X→ℝ) (hJ : C1Poly J) (hGref : Differentiable ℝ Gref) (hNPJ : C1Poly N) :
    let β := absoluteGain c v
    let t := ouPrecisionClock c v
    let U := relativeJointLog K₀ A β
    let H := fun z : S => upperPositionScore U z.1 z.2
    let G := fun p => Function.uncurry (relativeJointLog K₀ A (exp (-t p)*β))
    let g := fun p => posScore (G p)
    let E := fun p => ∫ z, cross G N f (p,z) ∂retainedLower (ν ⊗ₘ κ) (t p)
    (∀ z, q z=ENNReal.ofReal (R z.1*(stdDensity z.2*exp (U z.1 z.2)))) →
    ContDiff ℝ 2 (Function.uncurry U) → (∀ z, ‖fderiv ℝ (Function.uncurry U) z‖≤D*(1+‖z‖)^n) →
    (∀p∈Icc a (a+1), Primitive (G p) (f p)) → Measurable (Function.uncurry g) →
    Measurable (fun s : ℝ×S => jac (fun o => g s.1 (s.2.1,o)) s.2.2) →
    Measurable (fun s : ℝ×S => fderiv ℝ (momScore (G s.1)) s.2) →
    LowerData (ν ⊗ₘ κ) J Gref G c a v →
    (∫p, ∫z, hard G N f p z ∂retainedLower (ν ⊗ₘ κ) (t p) ∂bumpLaw a χ) =
      endpt (ν ⊗ₘ κ) J N G F c a v χ - ∫p, E p ∂bumpLaw a χ ∧
    |∫p, E p ∂bumpLaw a χ| ≤
      (1+4*v+4*v^2)*√(∫ z, ‖F z‖^2 ∂ν ⊗ₘ κ)*√(∫ z, ‖H z‖^2 ∂ν ⊗ₘ κ) := by
  intro β t U H G g E hden hU hgrad hP hg hj hw hd
  have pay := physical_density_correction ν K₀ κ A hc hc' ha hv hHi χ hχ R hR hRpos q hμ hb hC hTail n hD
    N hN hNc f F hf hfM hden hU hgrad hP hg hj hw
  have hm : HasMoment (ν ⊗ₘ κ) := hμ ▸ VisitAdjointDensityMoment.pair_density_exponential_moment hb hC q hTail
  exact ⟨closed_identity ν κ hc hc' ha hv χ hχ J Gref hJ hGref N hNPJ G f F hf hd hP hm pay.1, pay.2⟩

theorem interpolated_moving_position (ν : Measure X) [IsProbabilityMeasure ν]
    (K₀ κ : Kernel X X) [IsMarkovKernel K₀] [IsMarkovKernel κ] (A : X→ℝ)
    {a k h v : ℝ} (hk : 0≤k) (hk' : k≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (hWin : h*(v+2)≤3/2)
    (hHi : ∀x, κ x = retainedLaw ((normalizedKernel K₀ k h) x) (scaledGain k h v))
    (χ : ℝ→ℝ) (hχ : ∀p, χ p≤1) (R : X→ℝ) (hR : Continuous R) (hRpos : ∀x, 0<R x)
    (q : S→ℝ≥0∞) (hμ : ν ⊗ₘ κ = ((volume : Measure X).prod volume).withDensity q)
    {b C : ℝ} (hb : 0<b) (hC : 0≤C)
    (hTail : ∀ᵐ z ∂(volume : Measure X).prod volume, q z≤ENNReal.ofReal (C*exp (-b*‖z‖^2)))
    (n : ℕ) {D : ℝ} (hD : 0≤D) (N : X→Y→L[ℝ]X) (hN : ∀x, ‖N x‖≤1)
    (hNc : Continuous N) (f : ℝ→S→Y) (F : S→Y) (hf : ProjectedMark ν κ 0 a v F f)
    (hfM : Measurable (Function.uncurry f)) (J Gref : X→ℝ) (hJ : C1Poly J) (hGref : Differentiable ℝ Gref) (hNPJ : C1Poly N) :
    let β := scaledGain k h v
    let t := ouPrecisionClock 0 v
    let U := relativeJointLog (normalizedKernel K₀ k h) A β
    let H := fun z : S => upperPositionScore U z.1 z.2
    let G := fun p => Function.uncurry (relativeJointLog (normalizedKernel K₀ k h) A (exp (-t p)*β))
    let g := fun p => posScore (G p)
    let E := fun p => ∫ z, cross G N f (p,z) ∂retainedLower (ν ⊗ₘ κ) (t p)
    (∀ z, q z=ENNReal.ofReal (R z.1*(stdDensity z.2*exp (U z.1 z.2)))) →
    ContDiff ℝ 2 (Function.uncurry U) → (∀ z, ‖fderiv ℝ (Function.uncurry U) z‖≤D*(1+‖z‖)^n) →
    (∀p∈Icc a (a+1), Primitive (G p) (f p)) → Measurable (Function.uncurry g) →
    Measurable (fun s : ℝ×S => jac (fun o => g s.1 (s.2.1,o)) s.2.2) →
    Measurable (fun s : ℝ×S => fderiv ℝ (momScore (G s.1)) s.2) →
    LowerData (ν ⊗ₘ κ) J Gref G 0 a v →
    (∫p, ∫z, hard G N f p z ∂retainedLower (ν ⊗ₘ κ) (t p) ∂bumpLaw a χ) =
      endpt (ν ⊗ₘ κ) J N G F 0 a v χ - ∫p, E p ∂bumpLaw a χ ∧
    |∫p, E p ∂bumpLaw a χ| ≤
      (1+4*v+4*v^2)*√(∫ z, ‖F z‖^2 ∂ν ⊗ₘ κ)*√(∫ z, ‖H z‖^2 ∂ν ⊗ₘ κ) := by
  intro β t U H G g E hden hU hgrad hP hg hj hw hd
  have pay := interpolated_density_correction ν K₀ κ A hk hk' hh hh' ha hv hWin hHi χ hχ R hR hRpos q hμ hb hC hTail n hD
    N hN hNc f F hf hfM hden hU hgrad hP hg hj hw
  have hm : HasMoment (ν ⊗ₘ κ) := hμ ▸ VisitAdjointDensityMoment.pair_density_exponential_moment hb hC q hTail
  exact ⟨closed_identity ν κ (by norm_num) (by norm_num) ha hv χ hχ J Gref hJ hGref N hNPJ G f F hf hd hP hm pay.1, pay.2⟩


end
end ColdStartV13.VisitHardClosedIdentity
#print axioms ColdStartV13.VisitHardClosedIdentity.closed_identity
#print axioms ColdStartV13.VisitHardClosedIdentity.physical_moving_position
#print axioms ColdStartV13.VisitHardClosedIdentity.interpolated_moving_position
