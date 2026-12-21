import ColdStartV13.VisitHardGainSections
import ColdStartV13.VisitHardProjectedMeas
import ColdStartV13.VisitHardSignedPrice
import ColdStartV13.VisitHardSourceGrowth

namespace ColdStartV13.VisitHardJointCorrection
open MeasureTheory ProbabilityTheory Set Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUGradientBudget ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitDerivativeBump ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitHardPolynomialInputs ColdStartV13.VisitHardSourceWindow
open ColdStartV13.VisitHardSourceGrowth ColdStartV13.VisitHardGainSections
open ColdStartV13.ExponentialSquareMoment
open scoped RealInnerProductSpace MeasureTheory ProbabilityTheory
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X

/-- Primitive smoothness and polynomial tails of the *actual* fields. They
are needed only on the selected window. No mixed product integrability
or fibre or joint price is included. -/
structure Primitive (L : S→ℝ) (f : S→Y) : Prop where
  logC : ContDiff ℝ 2 L
  fC : ContDiff ℝ 2 f
  uC : ContDiff ℝ 2 (posScore L)
  fP : C1Poly f
  uP : C1Poly (posScore L)
  wC : ContDiff ℝ 2 (momScore L)
  wDP : Poly (fderiv ℝ (momScore L))

omit [DecidableEq I] in
def cross (L : ℝ→S→ℝ) (N : X→ Y→L[ℝ]X) (f : ℝ→S→Y) (s : ℝ×S) : ℝ :=
  ⟪N s.2.1 (f s.1 s.2),momentumBlock (momScore (L s.1)) s.2 (posScore (L s.1) s.2)⟫_ℝ

set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 190000 in
/-- The signed correction in the actual *joint lower law*, priced by the
two high second moments. No conditional or selected-window integral
is an assumption, nor is smoothness at lower precisions off the window. -/
theorem selected_source_correction (ν : Measure X) [IsProbabilityMeasure ν]
    (κ : Kernel X X) [IsMarkovKernel κ] {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128)
    (ha : 10≤a) (hv : a+1<v) (χ : ℝ→ℝ) (hχ : ∀p, χ p≤1)
    (ρ : ℝ→X→Measure X) (hLo : ∀ p∈Icc a (a+1), ∀x,
      ρ p x = ((κ x).prod Γ).map (observedPair (ouPrecisionClock c v p)))
    (hMom : HasMoment (ν ⊗ₘ κ)) (L : ℝ→S→ℝ) (N : X→ Y→L[ℝ]X) (hN : ∀x, ‖N x‖≤1)
    (f : ℝ→S→Y) (Fhi : S→Y) (Uhi : S→X) (hf : ProjectedMark ν κ c a v Fhi f)
    (hu : ProjectedMark ν κ c a v Uhi (fun p => posScore (L p)))
    (hP : ∀p∈Icc a (a+1), Primitive (L p) (f p))
    (hS : ∀p∈Icc a (a+1), ∀x, Nonempty (GibbsSection (ρ p x) (fun o =>
      momentumBlock (momScore (L p)) (x,o)) p))
    (hM : Measurable (cross L N f)) :
    let low := fun p => retainedLower (ν ⊗ₘ κ) (ouPrecisionClock c v p)
    let E := fun p => ∫ z, cross L N f (p,z) ∂low p
    Integrable E (bumpLaw a χ) ∧ |∫ p,E p ∂bumpLaw a χ| ≤
      (1+4*v+4*v^2)*√(∫ z,‖Fhi z‖^2 ∂ν ⊗ₘ κ)*√(∫ z,‖Uhi z‖^2 ∂ν ⊗ₘ κ) := by
  intro low E
  let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
  have hin : ∀ᵐ s : ℝ×X ∂ζ.prod ν, s.1∈Icc a (a+1) :=
    (Measure.quasiMeasurePreserving_fst (μ:=ζ) (ν:=ν)).ae (ae_restrict_mem measurableSet_Icc)
  have hm := simultaneous_lower_moments ν κ c a v ρ hMom hLo
  have hBM := VisitHardProjectedMeas.observed_absolute_meas ν κ c a v ρ hLo (cross L N f) hM
  obtain ⟨hBI,hbound⟩ := source_window_correction ν κ c a v hc hc' ha hv ρ hLo L N hN f Fhi Uhi hf hu
    (hin.mono fun s hs => hS _ hs _) (by
      filter_upwards [hin,hm] with s hs hρ
      let P := hP s.1 hs
      exact ⟨P.fC.comp ((contDiff_const (c:=s.2)).prodMk (contDiff_id (E:=X))),
        P.uC.comp ((contDiff_const (c:=s.2)).prodMk (contDiff_id (E:=X))),
        true_fibre_inputs (I:=I) (K:=K) (ρ s.1 s.2) hρ (L s.1) s.2 (N s.2) (f s.1) P.fP P.uP P.wC P.wDP⟩) hBM
  obtain ⟨hI,hSel⟩ := VisitHardSignedPrice.selected_actual_correction ν κ c a v χ hχ ρ hLo (cross L N f) hM
    (by
      filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Icc (a:=a) (b:=a+1))] with p hp
      filter_upwards [VisitHardFibreGrowth.observed_fibre_moments ν κ hMom] with x hx
      have hρ : HasMoment (ρ p x) := by rw [hLo _ hp]; exact hx _
      let P := hP p hp
      exact true_cross_integrable (I:=I) (K:=K) (ρ p x) hρ (L p) x (N x) (f p) P.fP P.uP P.wC P.wDP) hBI
  exact ⟨hI,hSel.trans hbound⟩

open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitRetainedLikelihoodBridge
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitInterpolatedMomentumLaw
open ColdStartV13.VisitInterpolatedMomentumPotential
open ColdStartV13.VisitInterpolatedSelectedOperator

/-- Select on either sign of the original physical Gaussian observation.
The lower Hessian/Gibbs curvature, the Bochner inputs, and every conditional
fibre integral are deduced, not branch-specific assumptions. -/
theorem physical_signed_correction (ν : Measure X) [IsProbabilityMeasure ν]
    (K₀ κ : Kernel X X) [IsMarkovKernel K₀] [IsMarkovKernel κ] (A : X→ℝ)
    {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : a+1<v)
    (χ : ℝ→ℝ) (hχ : ∀p, χ p≤1)
    (hHi : ∀ x, κ x = physicalMomentumLaw (K₀ x) c v)
    (hMom : HasMoment (ν ⊗ₘ κ)) (N : X→ Y→L[ℝ]X) (hN : ∀x, ‖N x‖≤1)
    (f : ℝ→S→Y) (Fhi : S→Y) (Uhi : S→X) (hf : ProjectedMark ν κ c a v Fhi f) :
    let L := fun p => Function.uncurry (relativeJointLog K₀ A (exp (-ouPrecisionClock c v p)*absoluteGain c v))
    let low := fun p => retainedLower (ν ⊗ₘ κ) (ouPrecisionClock c v p)
    let E := fun p => ∫ z, cross L N f (p,z) ∂low p
    ProjectedMark ν κ c a v Uhi (fun p => posScore (L p)) →
    (∀p∈Icc a (a+1), Primitive (L p) (f p)) → Measurable (cross L N f) →
    Integrable E (bumpLaw a χ) ∧ |∫ p,E p ∂bumpLaw a χ| ≤
      (1+4*v+4*v^2)*√(∫ z,‖Fhi z‖^2 ∂ν ⊗ₘ κ)*√(∫ z,‖Uhi z‖^2 ∂ν ⊗ₘ κ) := by
  intro L low E hu hP hM
  refine selected_source_correction ν κ hc hc' ha hv χ hχ
    (fun p x => physicalMomentumLaw (K₀ x) c p)
    (physical_observed_family K₀ κ hc hc' ha hv hHi) hMom L N hN f Fhi Uhi hf hu hP ?_ hM
  intro p hp x
  exact physical_gibbs_section K₀ A hc hc' (ha.trans hp.1) (hp.2.trans hv.le) x (hP p hp).logC

/-- The very same signed joint law estimate for the normalized two-projection
observed row. Its Hessian is that of the actual interpolated law. -/
theorem interpolated_signed_correction (ν : Measure X) [IsProbabilityMeasure ν]
    (K₀ κ : Kernel X X) [IsMarkovKernel K₀] [IsMarkovKernel κ] (A : X→ℝ)
    {a k h v : ℝ} (hk : 0≤k) (hk' : k≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (ha : 10≤a) (hv : a+1<v) (hWin : h*(v+2)≤3/2) (χ : ℝ→ℝ) (hχ : ∀p, χ p≤1)
    (hHi : ∀ x, κ x = interpolatedLaw (K₀ x) k h v)
    (hMom : HasMoment (ν ⊗ₘ κ)) (N : X→ Y→L[ℝ]X) (hN : ∀x, ‖N x‖≤1)
    (f : ℝ→S→Y) (Fhi : S→Y) (Uhi : S→X) (hf : ProjectedMark ν κ 0 a v Fhi f) :
    let L := fun p => Function.uncurry (relativeJointLog (normalizedKernel K₀ k h) A (exp (-ouPrecisionClock 0 v p)*scaledGain k h v))
    let low := fun p => retainedLower (ν ⊗ₘ κ) (ouPrecisionClock 0 v p)
    let E := fun p => ∫ z, cross L N f (p,z) ∂low p
    ProjectedMark ν κ 0 a v Uhi (fun p => posScore (L p)) →
    (∀p∈Icc a (a+1), Primitive (L p) (f p)) → Measurable (cross L N f) →
    Integrable E (bumpLaw a χ) ∧ |∫ p,E p ∂bumpLaw a χ| ≤
      (1+4*v+4*v^2)*√(∫ z,‖Fhi z‖^2 ∂ν ⊗ₘ κ)*√(∫ z,‖Uhi z‖^2 ∂ν ⊗ₘ κ) := by
  intro L low E hu hP hM
  refine selected_source_correction ν κ (by norm_num : (0:ℝ)≤0) (by norm_num) ha hv χ hχ
    (fun p x => interpolatedLaw (K₀ x) k h p)
    (interpolated_observed_family K₀ κ hk hk' hh hh' ha hv hWin hHi) hMom L N hN f Fhi Uhi hf hu hP ?_ hM
  intro p hp x
  exact interpolated_gibbs_section K₀ A hk hk' hh hh' (ha.trans hp.1) (hp.2.trans hv.le)
    hWin x (hP p hp).logC

end
end ColdStartV13.VisitHardJointCorrection
#print axioms ColdStartV13.VisitHardJointCorrection.selected_source_correction
#print axioms ColdStartV13.VisitHardJointCorrection.physical_signed_correction
#print axioms ColdStartV13.VisitHardJointCorrection.interpolated_signed_correction
