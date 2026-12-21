import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitTerminalAllMarkOmega
import ColdStartV13.VisitTerminalAllMarkShifted
import ColdStartV13.VisitCoefficientOriginalOmegaMeas
import ColdStartV13.VisitCoefficientNativeOmegaSum

/-! Numerical root and ancestor bank for the original Book. Every
predecessor is an output row (flag true), not the terminal-only false
row. The same finite bank supplies the Ω cap and the shifted-p guard,
leaving the current signed grid block separate. -/
namespace ColdStartV13.V0808GainBookTrueBank
open Set Finset Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy deltaEnergy)
open ColdStartV13.VisitCoefficientLocalEndpoint (energy)
open ColdStartV13.VisitCoefficientOmegaResidual (avg)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open scoped ENNReal BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

private theorem height (C : Data d) : C.H=C.H-1+1 := by
  have := C.k16
  change C.k/2=C.k/2-1+1
  omega

abbrev Ancestor (C : Data d) := Option (N C.p h)

def row (C : Data d) (H : C.H=h+1) (u : C.ClockChoice) (t : ℝ)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (j : Ancestor (h:=h) C) : ℝ→X→ℝ→ℝ≥0∞ :=
  j.elim (scoreEnergy C t Λ ζ)
    (fun w=>energy C u (root C w) (branch C H w) true .lag Λ ζ 1)

def S (C : Data d) (H : C.H=h+1) (u : C.ClockChoice) (t : ℝ)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (s p : ℝ) : ℝ≥0∞ :=
  ∑ j : Ancestor (h:=h) C,∫⁻ x,row C H u t Λ ζ j s x p ∂Λ.fst

theorem row_meas (C : Data d) (H : C.H=h+1) (u : C.ClockChoice) {t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (j : Ancestor (h:=h) C) :
    Measurable (fun z : ℝ×(X×ℝ)=>row C H u t Λ ζ j (clipLen z.1) z.2.1 (max 10 z.2.2)) := by
  cases j with
  | none => exact (VisitCoefficientOriginalOmegaMeas.initial C ht Λ ζ).1
  | some w =>
    exact VisitCoefficientOriginalOmegaMeas.local_energy C u (root C w) (branch C H w) true .lag Λ ζ

theorem omega :
    ∃ Amin : ℕ,∀ (d : ℕ) (C : Data d),Amin≤C.A →
    ∀ (u : C.ClockChoice) {t : ℝ},t∈Icc (0:ℝ) (1/2) →
    ∀ (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
      (ν : Measure (Space d)) [IsProbabilityMeasure ν],
      klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H),
    let H := height C
    (∫⁻ s,∫⁻ p,S C H u t Λ ζ (clipLen s) (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
      VisitTerminalAllMarkOmega.charge C.q*ENNReal.ofReal C.a*VisitTerminalAllMarkOmega.budget C step Λ ν Ipos := by
  obtain ⟨Amin,HA⟩ := VisitTerminalAllMarkOmega.actual
  refine ⟨Amin,?_⟩
  intro d C hA u t ht step Λ _ ν _ hKL Ipos ζ H
  unfold S
  rw [VisitCoefficientNativeOmegaSum.sum_avg C step Λ (row C H u t Λ ζ)
    (row_meas C H u ht Λ ζ),Fintype.sum_option]
  have hSrc := HA C hA step ht u Λ ν hKL Ipos ζ (fun _=>true)
  change avg C step Λ (scoreEnergy C t Λ ζ)+
      (∑ w : N C.p (C.H-1),avg C step Λ
        (energy C u (root C w) (branch C H w) true .lag Λ ζ 1))≤_
  refine le_trans ?_ hSrc
  exact add_le_add le_self_add (Finset.sum_le_sum (fun _ _=>le_self_add.trans le_self_add))

theorem terminal :
    ∃ Amin : ℕ,∀ (d : ℕ) (C : Data d),Amin≤C.A →
    ∀ (u : C.ClockChoice) {t : ℝ},t∈Icc (0:ℝ) (1/2) →
    ∀ (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
      (ν : Measure (Space d)) [IsProbabilityMeasure ν],
      klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (ζ : Reduction C.p C.H) {s p : ℝ},
      s∈Icc (0:ℝ) (1/16) → 10≤p → p≤endPoint C.L+6 →
    S C (height C) u t Λ ζ s p≤
      ENNReal.ofReal (C.q⁻¹^567)*(1+VisitTerminalNativeTail.Kex Λ ν) := by
  obtain ⟨Amin,HA⟩ := VisitTerminalAllMarkShifted.uniform
  refine ⟨Amin,?_⟩
  intro d C hA u t ht Λ _ ν _ hKL ζ s p hs hp hmax
  let H := height C
  let a : N C.p (C.H-1)→VisitTerminalNativeTail.Choice C :=
    fun w=>⟨root C w,branch C H w,true⟩
  have hC : (Fintype.card (N C.p (C.H-1)):ℝ)≤Fintype.card (Option (N C.p (C.H-1))) := by
    exact_mod_cast Fintype.card_le_of_injective
      (Option.some : N C.p (C.H-1)→Option (N C.p (C.H-1))) (fun _ _ h => Option.some.inj h)
  refine le_trans ?_ (HA C hA u Λ ν hKL ζ a
    (hC.trans (VisitTerminalRoughLagCard.actual C).2.1) hs ht hp hmax)
  unfold S
  rw [Fintype.sum_option]
  change (∫⁻ x,scoreEnergy C t Λ ζ s x p ∂Λ.fst)+
     (∑ w : N C.p (C.H-1),VisitTerminalNativeTail.actualLocal C u Λ (a w) ζ s p .lag)≤_
  exact add_le_add le_self_add (Finset.sum_le_sum (fun _ _=>le_self_add.trans le_self_add))

#assert_standard_axioms ColdStartV13.V0808GainBookTrueBank.omega
#assert_standard_axioms ColdStartV13.V0808GainBookTrueBank.terminal
end
end ColdStartV13.V0808GainBookTrueBank
