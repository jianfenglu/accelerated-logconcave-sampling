import ColdStartV13.VisitTerminalNativeTail
import ColdStartV13.VisitCoefficientNativeZeroGaussian
import ColdStartV13.VisitCoefficientActualInitialOrigin

namespace ColdStartV13.VisitTerminalAllGaussianOrigins
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.VisitController (firstRoot firstRoot_interior rootIndices)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitCoefficientFreshPhysicalCenter (center)
open ColdStartV13.VisitCoefficientInitialZeroFibre (score_eq delta_eq)
open ColdStartV13.VisitCoefficientLocalBarePoint (Field)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitTerminalNativeTail (Choice gaussianAll gaussianInitialScore gaussianInitialDelta gaussianLocal phaseEnergy phaseCap Kex)
open scoped ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 900000
variable {ι : Type*} [Fintype ι]

/-- Simultaneously bound all five literal pure-Gaussian source terms in
the original p⋆+6 mark bill. No nonempty terminal-local node set is needed. -/
theorem selected :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (u : C.ClockChoice) (Λ : Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ]
      (ζ : Reduction C.p C.H) (a : ι→Choice C) (s : ℝ) {t p : ℝ},
      t∈Icc (0:ℝ) (1/2) → 10≤p →
      gaussianAll C t u Λ ζ a s p ≤ 2+3*(Fintype.card ι:ℝ≥0∞) := by
  obtain ⟨A₀,hLocal⟩ := VisitCoefficientNativeZeroGaussian.actual 0
  obtain ⟨J,hInitial⟩ := VisitCoefficientInitialFitOrigin.zero_origin
  let Amin := max A₀ (max 6602 (2*(J+3)+1))
  refine ⟨Amin,?_⟩
  intro d C hA u Λ _ ζ a s t p ht hp
  have h₀ : A₀≤C.A := (le_max_left _ _).trans hA
  have h₁ : 6602≤C.A := (le_max_left 6602 (2*(J+3)+1)).trans ((le_max_right _ _).trans hA)
  have h₂ : 2*(J+3)+1≤C.A := (le_max_right 6602 _).trans ((le_max_right _ _).trans hA)
  let i₀ : Root C.p := ⟨firstRoot C.p,by
    unfold rootIndices
    exact List.mem_filter.mpr ⟨by simp,decide_eq_true (firstRoot_interior C.p1)⟩⟩
  let j₀ : Fin (C.H-1) := ⟨0,by
    have hh := C.k16
    unfold Data.H
    omega⟩
  let a₀ : Prefix C.p C.H := ⟨j₀,Fin.elim0⟩
  have hN := VisitCoefficientActualInitialOrigin.native C i₀ a₀ J h₁ h₂
  have hb : 1≤base C := by unfold base; exact one_le_pow₀ (by norm_num)
  have hp₀ : (base C)⁻¹^4≤(1:ℝ) := by
    have hl : (base C)⁻¹≤1 := inv_le_one_of_one_le₀ hb
    simpa only [one_pow] using (pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans hb)) hl 4)
  have hPrice : ENNReal.ofReal ((base C)⁻¹^4)≤1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp₀
  have hU : gaussianInitialScore C t Λ≤1 := by
    unfold gaussianInitialScore
    refine (lintegral_mono (g:=fun _=>1) (fun x=>?_)).trans (by simp [lintegral_const])
    rw [←score_eq C ht Λ ζ x hp]
    exact (hInitial C hN i₀ a₀ ht Λ ζ x p hp).1.trans hPrice
  have hΔ : gaussianInitialDelta C t Λ≤1 := by
    unfold gaussianInitialDelta
    refine (lintegral_mono (g:=fun _=>1) (fun x=>?_)).trans (by simp [lintegral_const])
    rw [←delta_eq C ht Λ ζ x hp]
    exact (hInitial C hN i₀ a₀ ht Λ ζ x p hp).2.trans hPrice
  have hF (j : ι) (f : Field) : gaussianLocal C u Λ (a j) ζ s p f≤1 := by
    unfold gaussianLocal
    refine (lintegral_mono (g:=fun _=>1) (fun x=>?_)).trans (by simp [lintegral_const])
    refine (lintegral_mono (g:=fun _=>1) (fun y=>?_)).trans (by simp [lintegral_const])
    have hj := hLocal C h₀ u (a j).root (a j).address (a j).output
      (center C.frame x (a j).root.val (List.ofFn (a j).address.2) y)
    cases f with
    | lag => simpa only [pow_zero,ENNReal.ofReal_one] using hj.1
    | vel => simpa only [VisitCoefficientLocalVelocityPrice.fibre,pow_zero,ENNReal.ofReal_one] using hj.2.1
    | residual => simpa only [VisitCoefficientLocalZeroResidual.fibre,pow_zero,ENNReal.ofReal_one] using hj.2.2
  unfold gaussianAll
  calc
    _ ≤ ((1:ℝ≥0∞)+1)+∑ j:ι,((1:ℝ≥0∞)+1+1) :=
      add_le_add (add_le_add hU hΔ)
        (Finset.sum_le_sum (fun j _=>add_le_add (add_le_add (hF j .lag) (hF j .vel)) (hF j .residual)))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring

/-- The Gaussian origins in the exact bounded-precision native mark bill
are all discharged. This supplies the numerical source summands only;
it is not a same-chart realization of the weighted score stack. -/
theorem through_pStar_plus_six :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (u : C.ClockChoice) (Λ : Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ]
      (ν : Measure (V (Fin d))) [IsProbabilityMeasure ν]
      (_hKL : klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤)
      (ζ : Reduction C.p C.H) (a : ι→Choice C) {s t p : ℝ},
      s∈Icc (0:ℝ) (1/16) → t∈Icc (0:ℝ) (1/2) → 10≤p → p≤endPoint C.L+6 →
      phaseEnergy C t u Λ ζ a s p ≤
        2*(2+3*(Fintype.card ι:ℝ≥0∞))+(4*phaseCap C (Fintype.card ι))*Kex Λ ν := by
  obtain ⟨Amin,hAmin⟩:=selected (ι:=ι)
  refine ⟨Amin,?_⟩
  intro d C hA u Λ _ ν _ hKL ζ a s t p hs ht hp hmax
  exact (VisitTerminalNativeTail.native C ht u Λ ν hKL ζ a hs hp hmax).trans
    (add_le_add (mul_le_mul' (le_refl (2:ℝ≥0∞)) (hAmin C hA u Λ ζ a s ht hp)) le_rfl)

end
end ColdStartV13.VisitTerminalAllGaussianOrigins
#print axioms ColdStartV13.VisitTerminalAllGaussianOrigins.selected
#print axioms ColdStartV13.VisitTerminalAllGaussianOrigins.through_pStar_plus_six
