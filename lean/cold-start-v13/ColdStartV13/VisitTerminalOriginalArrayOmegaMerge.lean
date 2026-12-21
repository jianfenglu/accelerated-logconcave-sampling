import ColdStartV13.VisitCoefficientOriginalOmegaBank
import ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaW

namespace ColdStartV13.VisitTerminalOriginalArrayOmegaMerge
open Set Finset Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledHstarPrice.Data (pricePolynomial)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy deltaEnergy)
open ColdStartV13.VisitCoefficientLocalEndpoint (energy)
open ColdStartV13.VisitCoefficientOriginalOmegaBank (field)
open ColdStartV13.VisitCoefficientWeightedTable (billRows initial_meas history)
open ColdStartV13.VisitCoefficientOmegaResidual (avg)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen clip_eq survival_support)
open ColdStartV13.VisitTerminalAllMarkOmega (budget charge)
open scoped ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- The theta-one physical E bank before integrating against the retained
position; no phase replacement or change in either outer measure. -/
def row (C : Data d) (H : C.H=h+1) (t : ℝ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (flag : N C.p h→Bool)
    (j : Bool ⊕ (N C.p h×Fin 3)) : ℝ→X→ℝ→ℝ≥0∞ :=
  j.elim (fun b=>if b then deltaEnergy C t Λ ζ else scoreEnergy C t Λ ζ)
    (fun w=>energy C u (root C w.1) (branch C H w.1) (flag w.1) (field w.2) Λ ζ 1)

theorem row_meas (C : Data d) (H : C.H=h+1) {t : ℝ} (ht : t∈Set.Icc 0 (1/2))
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (flag : N C.p h→Bool) (j : Bool ⊕ (N C.p h×Fin 3)) :
    Measurable (fun v : ℝ×(X×ℝ)=>row C H t u Λ ζ flag j (clipLen v.1) v.2.1 (max 10 v.2.2)) := by
  cases j with
  | inl b =>
    cases b
    · exact (VisitCoefficientOriginalOmegaMeas.initial C ht Λ ζ).1
    · exact (VisitCoefficientOriginalOmegaMeas.initial C ht Λ ζ).2
  | inr w =>
    exact VisitCoefficientOriginalOmegaMeas.local_energy C u (root C w.1)
      (branch C H w.1) (flag w.1) (field w.2) Λ ζ

theorem average_mul (C : Data d) (step : ℕ) (Λ : Measure (X×X))
    (P : ℝ≥0∞) (hP : P≠⊤) (F : ℝ→X→ℝ→ℝ≥0∞) :
    avg C step Λ (fun s x p=>P*F s x p)=P*avg C step Λ F := by
  unfold avg
  simp_rw [lintegral_const_mul' P _ hP]

/-- Join the exact physical E/lag bank and the same-law tested-H* bank,
after the p,s-pointwise whole-chart inequality. Only the native source
majorants need joint measurability; independently chosen k_p versions
are not required to be a jointly smooth precision family. -/
theorem actual :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (step : ℕ) {t : ℝ}, t∈Set.Icc (0:ℝ) (1/2) →
      ∀ (u : C.ClockChoice) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ν : Measure (Space d)) [IsProbabilityMeasure ν]
        (_hKL : klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤)
        (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H),
      let h := C.H-1
      let H : C.H=h+1 := by
        have hK:=C.k16
        dsimp [h,Data.H]
        omega
      ∀ (flag : N C.p h→Bool) (P Q : ℝ≥0∞),P≠⊤→Q≠⊤→
      ∀ (V : ℝ→ℝ→ℝ≥0∞),
        (∀ s∈Set.Icc (0:ℝ) (1/16),∀ p,10≤p→
          V s p≤P*(∑ j,∫⁻ x,row C H t u Λ ζ flag j s x p ∂Λ.fst)+
            Q*(∫⁻ x,billRows C t u (Λ.condKernel x) x ζ s p ∂Λ.fst)) →
        (∫⁻ s,∫⁻ p,V s (max 10 p) ∂bracketMeasure C.L ∂ClockSurvivalTablePrice.survivalMeasure d step)≤
          (P*charge C.q*ENNReal.ofReal C.a+Q*pricePolynomial C.q⁻¹)*budget C step Λ ν Ipos := by
  obtain ⟨Amin,hAmin⟩ := VisitCoefficientOriginalOmegaBank.actual
  refine ⟨Amin,?_⟩
  intro d C hA step t ht u Λ _ ν _ hKL Ipos ζ h H flag P Q hP hQ V hV
  let J := Bool ⊕ (N C.p h×Fin 3)
  let F : J→ℝ→(Space d)→ℝ→ℝ≥0∞ := row C H t u Λ ζ flag
  let R : ℝ→(Space d)→ℝ→ℝ≥0∞ := fun s x p=>billRows C t u (Λ.condKernel x) x ζ s p
  have hF (j : J) : Measurable (fun v : (ℝ×(Space d×ℝ))=>F j (clipLen v.1) v.2.1 (max 10 v.2.2)) :=
    row_meas C H ht u Λ ζ flag j
  have hClip (s : ℝ) : VisitTerminalCharts.clip (1/16) s=clipLen s := by
    unfold VisitTerminalCharts.clip clipLen
    rw [min_comm s (1/16)]
  have hR : Measurable (fun v : (ℝ×(Space d×ℝ))=>R (clipLen v.1) v.2.1 (max 10 v.2.2)) := by
    have hm := initial_meas C ht u Λ (fun z : (ℝ×(Space d×ℝ))=>z.2.1) (measurable_fst.comp measurable_snd)
      ζ Prod.fst (fun z=>z.2.2) measurable_fst (measurable_snd.comp measurable_snd)
    simpa only [hClip,R] using hm
  let A : J⊕Unit→ℝ→(Space d)→ℝ→ℝ≥0∞ := fun j=>j.elim
    (fun i s x p=>P*F i s x p) (fun _ s x p=>Q*R s x p)
  have hAmeas (j : J⊕Unit) : Measurable (fun v : (ℝ×(Space d×ℝ))=>A j (clipLen v.1) v.2.1 (max 10 v.2.2)) := by
    cases j with
    | inl i => exact measurable_const.mul (hF i)
    | inr _ => exact measurable_const.mul hR
  have hMerge := VisitCoefficientNativeOmegaSum.pull C step Λ A hAmeas V 1 (by norm_num) (by
    intro s hs
    apply Filter.Eventually.of_forall
    intro p
    simp only [one_mul,Fintype.sum_sum_type,Fintype.sum_unique,A,Sum.elim_inl,Sum.elim_inr]
    simp_rw [lintegral_const_mul' P _ hP,lintegral_const_mul' Q _ hQ,←Finset.mul_sum]
    exact hV s hs (max 10 p) (le_max_left _ _))
  have hFBound : (∑ j,avg C step Λ (F j))≤charge C.q*ENNReal.ofReal C.a*budget C step Λ ν Ipos := by
    rw [←VisitCoefficientNativeOmegaSum.sum_avg C step Λ F hF]
    apply le_trans _ (hAmin C hA step ht u Λ ν hKL Ipos ζ flag)
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [survival_support d step] with s hs
    apply lintegral_congr
    intro p
    rw [clip_eq hs]
    change (∑ j : Bool ⊕ (N C.p h×Fin 3),∫⁻ x,row C H t u Λ ζ flag j s x (max 10 p) ∂Λ.fst)=_
    simp only [Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_prod_type,row,Sum.elim_inl,Sum.elim_inr,
      Bool.false_eq_true,↓reduceIte]
    ac_rfl
  have hRBound : avg C step Λ R≤bill C step Λ ν Ipos := by
    apply le_trans _ (C.eq_table_price step ht u Λ ν hKL ζ Ipos)
    apply lintegral_mono_ae
    filter_upwards [survival_support d step] with s hs
    exact history C ht u Λ ζ hs
  simp only [one_mul,Fintype.sum_sum_type,Fintype.sum_unique,A,Sum.elim_inl,Sum.elim_inr] at hMerge
  simp_rw [average_mul C step Λ P hP,average_mul C step Λ Q hQ,←Finset.mul_sum] at hMerge
  refine hMerge.trans ((add_le_add (mul_le_mul' le_rfl hFBound) (mul_le_mul' le_rfl hRBound)).trans_eq ?_)
  unfold bill budget
  ring

end
end ColdStartV13.VisitTerminalOriginalArrayOmegaMerge
#print axioms ColdStartV13.VisitTerminalOriginalArrayOmegaMerge.average_mul
#print axioms ColdStartV13.VisitTerminalOriginalArrayOmegaMerge.actual
