import ColdStartV13.VisitStackAuxiliaryRefreshEnergy
import ColdStartV13.VisitStackAuxiliaryTerminal
import ColdStartV13.VisitMixedBracketTail

namespace ColdStartV13.VisitStackAuxiliaryNativePrices
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.VisitProjectionWeights ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitStackAuxiliaryBareGridPoint ColdStartV13.VisitStackAuxiliaryGridOmega
open ColdStartV13.VisitStackAuxiliaryTerminalCore ColdStartV13.VisitCoefficientOmegaResidual
open ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.VisitPrecisionAverage
open ColdStartV13.ClockSurvivalTablePrice ColdStartV13.VisitLengthDensity
open ColdStartV13.VisitStackAuxiliaryRefreshRow (zeroTime zeroSource)
open ColdStartV13.VisitStackPaidRiesz ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

private theorem avg_cap (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (f : ℝ→X→ℝ→ℝ≥0∞) (K : ℝ≥0∞)
    (h : ∀ s∈Ioc (0:ℝ) (1/16),∀ x p,10≤p→f s x p≤K) : avg C step Λ f≤K := by
  let : IsProbabilityMeasure (OuterTableColumns.bracketMeasure (C.L:ℝ)) :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hs₀ : ∀ᵐ s ∂survivalMeasure d step,s∈Ioc (0:ℝ) (1/16) := by
    have hh : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),s∈Ioc (0:ℝ) (1/16) :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun _ h=>⟨h.1,h.2.le⟩)
    exact (withDensity_absolutelyContinuous _ _).ae_le hh
  unfold avg
  apply le_trans _ ((mul_le_mul_right (survivalMeasure_mass_le_one d step) K).trans_eq (mul_one K))
  rw [←lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [hs₀] with s hs
  apply le_trans _ (show (∫⁻ _ : X,K ∂Λ.fst)=K by simp).le
  apply lintegral_mono
  intro x
  exact (lintegral_mono (fun p : ℝ=>h s hs x (max 10 p) (le_max_left _ _))).trans (by simp)

/-- Native auxiliary fitted-row prices at the actual source law.
The sole independent numerical input is the *same* original Gaussian
fixed-centre fitted-score bound, on this chart and its native gains. -/
theorem actual (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (cl : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞)
    (ζ : Reduction C.p C.H) (i : Root C.p) (a : Prefix C.p C.H)
    (k : Option (Cube C.p)) (u : Icc (0:ℝ) 1) (K : ℝ≥0∞) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    ∀(θ : X→B≃ᵐB) (_ : ∀α b,θ α b=b+correction C.frame hr.1 hr.2 (pairTimes (zeroTime u) k) α b),
    (∀α : X,(∫⁻ z : B,ENNReal.ofReal
      (∑ b : Option Bool,‖pairPaid r
        (zeroSource (gibbs (scaledPotential C.U C.a)) r
          (pairG₁ C.q k) (pairG₂ C.q C.L k) θ (α,z)) b‖^2)
      ∂((stdGaussian X).prod (stdGaussian X)))≤K) →
    let E := energy C i a Λ ζ k (zeroTime u) θ
    (avg C step Λ (E 1)≤2*K+
        (4*ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a))*bill C step Λ ν Ipos) ∧
    ∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→p≤endPoint C.L+6→
      (∫⁻ x,E 1 s x p ∂Λ.fst)≤2*K+
        (4*localCap C .lag)*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  intro l r hr θ hθ hFresh E
  have hZ (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (x : X) (p : ℝ) (hp : 10≤p) :
      E 0 s x p≤K := VisitStackAuxiliaryRefreshEnergy.zero_le C Λ x i a ζ s p hs hp k u K θ hθ hFresh
  refine ⟨?_,?_⟩
  · have hb : avg C step Λ (E 0)≤K :=
      avg_cap C step Λ (E 0) K (fun s hs=>hZ s ⟨hs.1.le,hs.2⟩)
    exact (VisitStackAuxiliaryGridOmega.actual C step ht cl Λ ν hKL Ipos ζ i a k (zeroTime u) θ hθ).trans
      (add_le_add (mul_le_mul_right hb 2) le_rfl)
  · intro s hs p hp hmax
    have h0 : (∫⁻ x,E 0 s x p ∂Λ.fst)≤K := by
      apply le_trans _ (show (∫⁻ _ : X,K ∂Λ.fst)≤K by simp)
      exact lintegral_mono (fun x=>hZ s hs x p hp)
    by_cases hz : s=0
    · have he (x : X) : E 1 s x p=E 0 s x p := by
        subst s
        have hret (τ : ℝ):localRetained ζ (nodeSlot C i a) 0 τ=fun _=>0 := by
          funext j
          simp [localRetained,VisitCoefficientPhysicalPath.retained]
        dsimp [E,energy]
        rw [hret,hret]
      simp_rw [he]
      exact (h0.trans (le_mul_of_one_le_left zero_le (by norm_num : (1:ℝ≥0∞)≤2))).trans
        (le_add_of_nonneg_right zero_le)
    · have hs' : s∈Ioc (0:ℝ) (1/16) := ⟨lt_of_le_of_ne hs.1 (Ne.symm hz),hs.2⟩
      exact (VisitStackAuxiliaryTerminal.pointwise C ht cl Λ ν hKL i a ζ hs' hp hmax k (zeroTime u) θ hθ).trans
        (add_le_add (mul_le_mul_right h0 2) le_rfl)
end
end ColdStartV13.VisitStackAuxiliaryNativePrices
#print axioms ColdStartV13.VisitStackAuxiliaryNativePrices.actual
