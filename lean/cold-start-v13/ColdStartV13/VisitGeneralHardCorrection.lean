import ColdStartV13.VisitHardJointCorrection
import ColdStartV13.VisitGeneralHardCross
namespace ColdStartV13.VisitGeneralHardCorrection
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


open ColdStartV13.VisitGeneralGainClock
open ColdStartV13.VisitHardJointCorrection (Primitive cross)
open ColdStartV13.VisitHardCorrectionWindow (jac)
set_option maxHeartbeats 550000
theorem selected_source_correction (ν : Measure X) [IsProbabilityMeasure ν]
    (κ : Kernel X X) [IsMarkovKernel κ] {gain dg : ℝ→ℝ} {a v m : ℝ} (wg : Window gain dg a v m)
    (htM : Measurable (time gain v)) {R : ℝ} (hR : 10≤R) (χ : ℝ→ℝ) (hχ : ∀p, χ p≤1)
    (ρ : ℝ→X→Measure X) (hLo : ∀ p∈Icc a (a+1), ∀x,
      ρ p x = ((κ x).prod Γ).map (observedPair (time gain v p)))
    (hMom : HasMoment (ν ⊗ₘ κ)) (L : ℝ→S→ℝ) (N : X→ Y→L[ℝ]X) (hN : ∀x, ‖N x‖≤1)
    (f : ℝ→S→Y) (Fhi : S→Y) (Uhi : S→X) (hf : VisitGeneralActualEasyRead.ProjectedMark ν κ a (time gain v) Fhi f)
    (hu : VisitGeneralActualEasyRead.ProjectedMark ν κ a (time gain v) Uhi (fun p => posScore (L p)))
    (hfV : Measurable (fun s : ℝ×S => ‖f s.1 s.2‖^2))
    (hfD : Measurable (fun s : ℝ×S => jac (fun o => f s.1 (s.2.1,o)) s.2.2))
    (huV : Measurable (fun s : ℝ×S => ‖posScore (L s.1) s.2‖^2))
    (huD : Measurable (fun s : ℝ×S => jac (fun o => posScore (L s.1) (s.2.1,o)) s.2.2))
    (hP : ∀p∈Icc a (a+1), Primitive (L p) (f p))
    (hS : ∀p∈Icc a (a+1), ∀x, Nonempty (GibbsSection (ρ p x) (fun o =>
      momentumBlock (momScore (L p)) (x,o)) R))
    (hM : Measurable (cross L N f)) :
    let low := fun p => retainedLower (ν ⊗ₘ κ) (time gain v p)
    let E := fun p => ∫ z, cross L N f (p,z) ∂low p
    Integrable E (bumpLaw a χ) ∧ |∫ p,E p ∂bumpLaw a χ| ≤
      (1+4*R+v^2/m/2)*√(∫ z,‖Fhi z‖^2 ∂ν ⊗ₘ κ)*√(∫ z,‖Uhi z‖^2 ∂ν ⊗ₘ κ) := by
  intro low E
  let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
  have hin : ∀ᵐ s : ℝ×X ∂ζ.prod ν, s.1∈Icc a (a+1) :=
    (Measure.quasiMeasurePreserving_fst (μ:=ζ) (ν:=ν)).ae (ae_restrict_mem measurableSet_Icc)
  have hm := VisitGeneralHardFibres.simultaneous_lower_moments ν κ a (time gain v) ρ hMom hLo
  have hBM := VisitGeneralHardFibres.observed_absolute_meas ν κ a (time gain v) htM ρ hLo (cross L N f) hM
  obtain ⟨hBI,hbound⟩ := VisitGeneralHardCross.source_window_correction ν κ wg htM hR ρ hLo L N hN f Fhi Uhi hf hu hfV hfD huV huD
    (hin.mono fun s hs => hS _ hs _) (by
      filter_upwards [hin,hm] with s hs hρ
      let P := hP s.1 hs
      exact ⟨P.fC.comp ((contDiff_const (c:=s.2)).prodMk (contDiff_id (E:=X))),
        P.uC.comp ((contDiff_const (c:=s.2)).prodMk (contDiff_id (E:=X))),
        true_fibre_inputs (I:=I) (K:=K) (ρ s.1 s.2) hρ (L s.1) s.2 (N s.2) (f s.1) P.fP P.uP P.wC P.wDP⟩) hBM
  obtain ⟨hI,hSel⟩ := VisitGeneralHardFibres.selected_actual_correction ν κ a (time gain v) htM χ hχ ρ hLo (cross L N f) hM
    (by
      filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Icc (a:=a) (b:=a+1))] with p hp
      filter_upwards [VisitHardFibreGrowth.observed_fibre_moments ν κ hMom] with x hx
      have hρ : HasMoment (ρ p x) := by rw [hLo _ hp]; exact hx _
      let P := hP p hp
      exact true_cross_integrable (I:=I) (K:=K) (ρ p x) hρ (L p) x (N x) (f p) P.fP P.uP P.wC P.wDP) hBI
  exact ⟨hI,hSel.trans hbound⟩
end
end ColdStartV13.VisitGeneralHardCorrection
#print axioms ColdStartV13.VisitGeneralHardCorrection.selected_source_correction
