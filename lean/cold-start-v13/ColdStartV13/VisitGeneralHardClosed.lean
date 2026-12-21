import ColdStartV13.VisitHardClosedIdentity
import ColdStartV13.VisitGeneralHardRawProjection
import ColdStartV13.VisitGeneralHardRawPair
import ColdStartV13.VisitGeneralHardSignedIdentity
import ColdStartV13.VisitGeneralHEnvelope
namespace ColdStartV13.VisitGeneralHardClosed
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


open ColdStartV13.VisitHardClosedIdentity (hard)
structure LowerData (μ : Measure S) (J G : X→ℝ) (L : ℝ→S→ℝ) (t : ℝ→ℝ) (a : ℝ) : Prop where
  density : ∀p∈Icc a (a+1), retainedLower μ (t p) = lowerLaw J G (L p)
  tails : ∀p∈Icc a (a+1), ∃ b>0, ∃ C≥0, ∀ᵐ z ∂(volume : Measure S),
    exp (lowerLog J G (L p) z) ≤ C*exp (-b*‖z‖^2)
  logP : ∀p∈Icc a (a+1), Poly (fderiv ℝ (L p))
  wDM : Measurable (fun s : ℝ×S => fderiv ℝ (momScore (L s.1)) s.2)
  wDDM : Measurable (fun s : ℝ×S => fderiv ℝ (fderiv ℝ (momScore (L s.1))) s.2)
  jets : ∃D≥0, ∃ n : ℕ, ∀p∈Icc a (a+1), ∀z,
    ‖fderiv ℝ (momScore (L p)) z‖≤D*(1+‖z‖)^n ∧
    ‖fderiv ℝ (fderiv ℝ (momScore (L p))) z‖≤D*(1+‖z‖)^n
def endpt (μ : Measure S) (J : X→ℝ) (N : X→Y→L[ℝ]X) (L : ℝ→S→ℝ)
    (F : S→Y) (t : ℝ→ℝ) (a : ℝ) (χ : ℝ→ℝ) :=
  ∫ z, ⟪F z,localDiv (std (I:=I)) (gradient J)
    (sourceR N (VisitGeneralSelectedScore.chosen (fun p => momScore (L p)) t a χ z.2)) z.1⟫_ℝ ∂μ
omit [DecidableEq I] in
theorem closed_identity (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X) [IsMarkovKernel κ]
    {a : ℝ} (t : ℝ→ℝ) (htM : Measurable t) (htP : ∀ p∈Icc a (a+1), 0≤t p)
    (χ : ℝ→ℝ) (hχ : ∀p,χ p≤1) (J G : X→ℝ) (hJ : C1Poly J) (hG : Differentiable ℝ G)
    (N : X→Y→L[ℝ]X) (hN : C1Poly N) (L : ℝ→S→ℝ) (f : ℝ→S→Y) (F : S→Y)
    (hf : VisitGeneralActualEasyRead.ProjectedMark ν κ a t F f) (hd : LowerData (ν ⊗ₘ κ) J G L t a)
    (hP : ∀ p∈Icc a (a+1), Primitive (L p) (f p)) (hMom : HasMoment (ν ⊗ₘ κ)) :
    let μ := ν ⊗ₘ κ
    let low := fun p => retainedLower μ (t p)
    let pay := fun p => ∫ z, cross L N f (p,z) ∂low p
    let ρ := bumpLaw a χ
    Integrable pay ρ →
    (∫p, ∫z,hard L N f p z ∂low p ∂ρ) = endpt μ J N L F t a χ - ∫p,pay p ∂ρ := by
  intro μ low pay ρ hB
  let w := fun p => momScore (L p)
  have hin : ∀ᵐ p ∂ρ,p∈Icc a (a+1) := bumpLaw_supported a χ
  obtain ⟨D,hD,n,hjet⟩ := hd.jets
  have hW : ∀p∈Icc a (a+1), ContDiff ℝ 2 (w p) := fun p hp => (hP p hp).wC
  have hK := VisitGeneralHardRawPair.raw_adjoint_pair μ hMom J N hJ hN w t htM htP χ hχ F hf.highL2 hW hd.wDM hd.wDDM n hD hjet
  have hE := VisitGeneralHardRawProjection.raw_projection ν κ t χ hχ F f hf (fun p hp => (hP p hp).fC.continuous)
  have hDiv (p : ℝ) (hp : p∈Icc a (a+1)) : StronglyMeasurable (lowerDiv J N w p) := by
    have eql : lowerDiv J N w p = observedJet J N w p := funext (observedJet_eq J N hN.1.differentiable_one w p (hW p hp))
    rw [eql]
    exact ((observedJet_meas J N hJ hN w hd.wDM hd.wDDM).comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
  have hA := VisitGeneralHardReference.projected_adjoint_pair_integrable μ J N w t a χ hχ f F
    (hf.highL2.integrable (by norm_num)) hK (by
      filter_upwards [hin,hE] with p hp he
      exact ⟨hDiv p hp,(hP p hp).fC.continuous.stronglyMeasurable,he⟩)
  apply VisitGeneralHardSignedIdentity.signed_hard_window μ J G hJ hG L N hN f F (hf.highL2.integrable (by norm_num))
    t a χ hχ _ _ hK _ hA hB
  · filter_upwards [hin] with p hp
    exact ⟨hd.density p hp,(hP p hp).logC,hd.logP p hp,hW p hp,
      ⟨D,hD,n,fun z => (hjet p hp z).1⟩,⟨D,hD,n,fun z => (hjet p hp z).2⟩,
      (hP p hp).fP,hd.tails p hp⟩
  · apply ae_of_all
    intro z
    apply VisitGeneralHEnvelope.clock_position_envelope_of_polynomial w t htM htP χ hχ
      hW hd.wDM hd.wDDM z.1 z.2 (Metric.ball_mem_nhds z.1 zero_lt_one) (C:=D*(2+‖z.1‖)^n) (by positivity) n
    intro x hx p hp o
    have hh := VisitActualUpperDensityInputs.local_polynomial D hD n z.1 x o hx
    exact ⟨((hjet p hp (x,o)).1).trans hh,((hjet p hp (x,o)).2).trans hh⟩
  · filter_upwards [hin,hE] with p hp he
    exact ⟨hDiv p hp,he⟩
end
end ColdStartV13.VisitGeneralHardClosed
#print axioms ColdStartV13.VisitGeneralHardClosed.closed_identity
