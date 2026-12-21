import ColdStartV13.VisitCoefficientNativeOmegaSum
import ColdStartV13.VisitCoefficientOriginalOmegaMeas
import ColdStartV13.VisitTerminalAllMarkOmega

namespace ColdStartV13.VisitCoefficientOriginalOmegaBank
open Set Finset Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy deltaEnergy)
open ColdStartV13.VisitCoefficientLocalEndpoint (energy)
open ColdStartV13.VisitCoefficientLocalBarePoint (Field)
open ColdStartV13.VisitCoefficientOmegaResidual (avg)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen clip_eq survival_support)
open ColdStartV13.VisitTerminalAllMarkOmega (budget charge)
open scoped ENNReal
noncomputable section
local notation "X" d:max => Space d
local notation "T" d:max => ℝ×(Space d×ℝ)

def field (j : Fin 3) : Field :=
  Fin.cases .lag (Fin.cases .vel (fun _=>.residual)) j

/-- Original unweighted physical mark-energy sum, on the original
length/precision pair and its actual retained previous phase.
Particular lag-only weighted chart contributions are separate. -/
theorem actual :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (step : ℕ) {t : ℝ}, t∈Icc (0:ℝ) (1/2) →
      ∀ (u : C.ClockChoice) (Λ : Measure ((X d)×(X d))) [IsProbabilityMeasure Λ]
        (ν : Measure (X d)) [IsProbabilityMeasure ν]
        (_hKL : klDiv Λ (ν.prod (stdGaussian (X d)))≠⊤)
        (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H),
      let h:=C.H-1
      let H : C.H=h+1 := by
        have hK:=C.k16
        dsimp [h,Data.H]
        omega
      ∀ flag : N C.p h→Bool,
      let R := fun s p=>
        (∫⁻ x,scoreEnergy C t Λ ζ s x p ∂Λ.fst)+
        (∫⁻ x,deltaEnergy C t Λ ζ s x p ∂Λ.fst)+
        ∑ w,∑ j : Fin 3,∫⁻ x,energy C u (root C w) (branch C H w) (flag w) (field j) Λ ζ 1 s x p ∂Λ.fst
      (∫⁻ s,∫⁻ p,R s (max 10 p) ∂bracketMeasure C.L
        ∂ClockSurvivalTablePrice.survivalMeasure d step)≤
        charge C.q*ENNReal.ofReal C.a*budget C step Λ ν Ipos := by
  obtain ⟨Amin,hAmin⟩ := VisitTerminalAllMarkOmega.actual
  refine ⟨Amin,?_⟩
  intro d C hA step t ht u Λ _ ν _ hKL Ipos ζ h H flag R
  let F : Bool ⊕ (N C.p h×Fin 3)→ℝ→(X d)→ℝ→ℝ≥0∞ := fun j=>
    j.elim (fun b=>if b then deltaEnergy C t Λ ζ else scoreEnergy C t Λ ζ)
      (fun w=>energy C u (root C w.1) (branch C H w.1) (flag w.1) (field w.2) Λ ζ 1)
  have hF (j : Bool ⊕ (N C.p h×Fin 3)) : Measurable (fun z : T d=>F j (clipLen z.1) z.2.1 (max 10 z.2.2)) := by
    cases j with
    | inl b =>
      cases b
      · exact (VisitCoefficientOriginalOmegaMeas.initial C ht Λ ζ).1
      · exact (VisitCoefficientOriginalOmegaMeas.initial C ht Λ ζ).2
    | inr w =>
      exact VisitCoefficientOriginalOmegaMeas.local_energy C u (root C w.1)
        (branch C H w.1) (flag w.1) (field w.2) Λ ζ
  have hEq : (∫⁻ s,∫⁻ p,R s (max 10 p) ∂bracketMeasure C.L
      ∂ClockSurvivalTablePrice.survivalMeasure d step)=∑ j,avg C step Λ (F j) := by
    rw [←VisitCoefficientNativeOmegaSum.sum_avg C step Λ F hF]
    apply lintegral_congr_ae
    filter_upwards [survival_support d step] with s hs
    apply lintegral_congr
    intro p
    rw [clip_eq hs]
    simp only [Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_prod_type,F,Sum.elim_inl,Sum.elim_inr,
      Bool.false_eq_true,↓reduceIte,R]
    ac_rfl
  rw [hEq]
  have hSource := hAmin C hA step ht u Λ ν hKL Ipos ζ flag
  apply le_trans _ hSource
  apply le_of_eq
  have hField (A : Field→ℝ≥0∞) : (∑ j,A (field j))=A .lag+A .vel+A .residual := by
    rw [Fin.sum_univ_three,show field (0:Fin 3)=.lag from rfl,
      show field (1:Fin 3)=.vel from rfl,show field (2:Fin 3)=.residual from rfl]
  let B := fun (w : N C.p h) f=>avg C step Λ (energy C u (root C w) (branch C H w) (flag w) f Λ ζ 1)
  have hLocal : (∑ w,∑ j,B w (field j))=(∑ w,(B w .lag+B w .vel+B w .residual)) := by
    apply Finset.sum_congr rfl
    intro w _
    exact hField (B w)
  simp only [Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_prod_type,F,Sum.elim_inl,Sum.elim_inr,
    Bool.false_eq_true,↓reduceIte]
  change avg C step Λ (deltaEnergy C t Λ ζ)+avg C step Λ (scoreEnergy C t Λ ζ)+
    (∑ w,∑ j,B w (field j))=_
  rw [hLocal]
  ac_rfl

end
end ColdStartV13.VisitCoefficientOriginalOmegaBank
#print axioms ColdStartV13.VisitCoefficientOriginalOmegaBank.actual
