import ColdStartV13.V0808GainChronologicalPrimitiveSplice
import ColdStartV13.V0808GainChronologicalReceiver

/-! Chronological hGain from the exact primitive after precision
Fubini. This variant only consumes the signed Ω identity from the
same law, so a second derivative-under-bracket argument is not required.
It has the same finite maximum, tail coefficient and signed payments. -/
namespace ColdStartV13.V0808GainChronologicalIntegratedReceiver
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808GainMaximumReadback (Path t₀ Kpath)
open ColdStartV13.V0808GainChronologicalAngle (coefficient cutoff_angle)
open ColdStartV13.V0808GainChronologicalCurvature
  (scalePath time_scalePath omega_bound av_bound finite_curvature)
open ColdStartV13.VisitLengthEnds (cutoffConstant)
open ColdStartV13.VisitLengthDensity (law hi)
open ColdStartV13.VisitLengthOmega (omega)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure survivalMeasure_mass_le_one)
open ColdStartV13.V0808GainAvTail (bill)
open scoped Interval ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d


open V0808GainChronologicalReceiver (angleLaw angleProfile angleMean tailPrice angle_paid)

theorem actual (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (Ipos : ℝ≥0∞) (hI : Ipos≠⊤) (r : Path C) (C₀ η : ℝ)
    (pairing anchor E : ℝ→ℝ) (gainError fresh : ℝ)
    (hKθ : Integrable (angleProfile C step Λ r) angleLaw)
    (hC : Integrable pairing (law d step)) (hF : Integrable anchor (law d step)) :
    let τ := t₀ C r
    let δ := coefficient C r
    let T := (bill C step Λ ν Ipos).toReal
    let K := Kpath C Λ r
    ((τ+δ)*omega d step K=(∫s,pairing s ∂law d step)-pairing 0-omega d step E) →
    (∫s,pairing s-anchor s ∂law d step)=angleMean C step Λ r+gainError+fresh →
    |τ*gainError|+|τ*fresh|+|τ*omega d step E|+|τ*(pairing 0-C₀)|≤η*T →
    |τ^2*omega d step K-τ*(∫s,anchor s-C₀ ∂law d step)|≤
      C.q^2*sSup (range (fun j : Path C=>(t₀ C j)^2*omega d step (Kpath C Λ j)))+
        (η+tailPrice C)*T := by
  intro τ δ T K hΩ hAv hPaid
  have hAngle := angle_paid C step Λ ν hKL Ipos hI r hKθ
  have hM := (V0808GainMaximumReadback.actual C step Λ
    (V0808GainTableMaximumFinite.fin C step Λ ν hKL)).2.2
  rw [hM,integral_sub hF (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [integral_sub hC hF] at hAv
  have hEq : τ^2*omega d step K-τ*((∫s,anchor s ∂law d step)-C₀)=
      (τ*angleMean C step Λ r-τ*δ*omega d step K)+
        (((τ*gainError+τ*fresh)-τ*omega d step E)-τ*(pairing 0-C₀)) := by
    have h := congrArg (fun z : ℝ=>τ*z) hΩ
    have h' := congrArg (fun z : ℝ=>τ*z) hAv
    linear_combination h+h'
  rw [hEq]
  have hErr :
      |((τ*gainError+τ*fresh)-τ*omega d step E)-τ*(pairing 0-C₀)| ≤ η*T := by
    calc
      _ ≤ |(τ*gainError+τ*fresh)-τ*omega d step E|+|τ*(pairing 0-C₀)| := abs_sub _ _
      _ ≤ (|τ*gainError+τ*fresh|+|τ*omega d step E|)+|τ*(pairing 0-C₀)| :=
        add_le_add (abs_sub _ _) le_rfl
      _ ≤ (|τ*gainError|+|τ*fresh|+|τ*omega d step E|)+|τ*(pairing 0-C₀)| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ _ := hPaid
  exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans hAngle) hErr)).trans_eq (by ring)


end
end ColdStartV13.V0808GainChronologicalIntegratedReceiver
#assert_standard_axioms ColdStartV13.V0808GainChronologicalIntegratedReceiver.actual
#print axioms ColdStartV13.V0808GainChronologicalIntegratedReceiver.actual
