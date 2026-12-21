import ColdStartV13.VisitActualAdjointClock
import ColdStartV13.VisitAdjointMomentumJet
import ColdStartV13.VisitGeneralSelectedField

namespace ColdStartV13.VisitGeneralSelectedSmooth
open MeasureTheory Filter Set ProbabilityTheory
open ColdStartV13.VisitParametricSecondJet ColdStartV13.VisitDerivativeBump
open ColdStartV13.OUGradientBudget ColdStartV13.VisitAdjointMomentumJet
open ColdStartV13.VisitAdjointWindowJet
open ColdStartV13.GaussianSobolev (V)
open scoped Topology ContDiff ENNReal
noncomputable section
variable {E F N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N]

def clockRead (t : ℝ→ℝ) (p : ℝ) (o z : N) : N :=
  observedPair (t p) (o,z)

def clockField (t : ℝ→ℝ) (o : N) (Q : E → ℝ × N → F)
    (x : E) (w : ℝ × N) : F :=
  Q x (w.1, clockRead t w.1 o w.2)

omit [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] in
theorem norm_clockRead_le (t : ℝ→ℝ) {p : ℝ} (h : 0 ≤ t p)
    (o z : N) : ‖clockRead t p o z‖ ≤ ‖o‖ + ‖z‖ := by
  unfold clockRead
  rw [observedPair_eq_ou h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hr : Real.exp (-(t p)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)
  have hs : Real.sqrt (1-Real.exp (-2*(t p))) ≤ 1 := by
    exact (Real.sqrt_le_sqrt (by linarith [Real.exp_pos (-2*(t p))])).trans_eq Real.sqrt_one
  exact add_le_add ((mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans_eq (one_mul _))
    ((mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans_eq (one_mul _))

def clock (ρ : Measure ℝ) (γ : Measure N) (t : ℝ→ℝ) (o : N)
    (Q : E → ℝ × N → F) (x : E) : F :=
  ∫ w, clockField t o Q x w ∂ρ.prod γ

omit [CompleteSpace F] in
/-- The actual selected precision law is `ρ` (Lebesgue precision with the
bump and sign indicator). The upper observed momentum `o` stays fixed in
the spatial derivative. Polynomial bounds on the unaveraged spatial jets
supply the complete dominated-differentiation envelope. -/
theorem actual_selected_clock_C2 (ρ : Measure ℝ) [IsFiniteMeasure ρ] (γ : Measure N)
    [IsGaussian γ] (t : ℝ→ℝ) (o : N) (Q : E → ℝ × N → F)
    (htM : Measurable t) (ht : ∀ᵐ p ∂ρ, 0 ≤ t p)
    (hSmooth : ∀ w, ContDiff ℝ 2 (fun x => Q x w))
    (hM : ∀ x, StronglyMeasurable (Q x) ∧ StronglyMeasurable (firstJet Q x) ∧
      StronglyMeasurable (secondJet Q x))
    (hGrowth : ∀ x, ∃ s ∈ 𝓝 x, ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧
      ∀ᵐ p ∂ρ, ∀ y ∈ s, ∀ o' : N,
        ‖Q y (p,o')‖ ≤ C * (1 + ‖o'‖) ^ n ∧
        ‖firstJet Q y (p,o')‖ ≤ C * (1 + ‖o'‖) ^ n ∧
        ‖secondJet Q y (p,o')‖ ≤ C * (1 + ‖o'‖) ^ n) :
    (∀ x, HasFDerivAt (clock ρ γ t o Q)
      (∫ w, firstJet (clockField t o Q) x w ∂ρ.prod γ) x) ∧
    (∀ x, HasFDerivAt
      (fun y => ∫ w, firstJet (clockField t o Q) y w ∂ρ.prod γ)
      (∫ w, secondJet (clockField t o Q) x w ∂ρ.prod γ) x) ∧
    ContDiff ℝ 2 (clock ρ γ t o Q) ∧
    (∀ x, Integrable (clockField t o Q x) (ρ.prod γ)) := by
  apply gaussian_window_has_two_jets ρ γ (clockField t o Q)
  · exact ae_of_all _ fun w => hSmooth _
  · have hm : Measurable (fun w : ℝ × N => (w.1, clockRead t w.1 o w.2)) := by
      unfold clockRead observedPair ColdStartV13.OUIntegratedMark.clock
      fun_prop
    intro x
    exact ⟨((hM x).1.comp_measurable hm).aestronglyMeasurable,
      ((hM x).2.1.comp_measurable hm).aestronglyMeasurable,
      ((hM x).2.2.comp_measurable hm).aestronglyMeasurable⟩
  · intro x
    obtain ⟨s, hs, C, n, hC, hp⟩ := hGrowth x
    let A := 2 + ‖o‖
    refine ⟨s, hs, C * A ^ n, n, by positivity, ?_⟩
    have hF (P : ℝ → Prop) (hP : ∀ᵐ p ∂ρ, P p) : ∀ᵐ w : ℝ × N ∂ρ.prod γ, P w.1 :=
      (measurePreserving_fst (μ:=ρ) (ν:=γ)).quasiMeasurePreserving.ae hP
    filter_upwards [hF _ ht, hF _ hp] with w hw hj
    intro y hy
    have hzz : 1 + ‖clockRead t w.1 o w.2‖ ≤ A * max 1 ‖w.2‖ := by
      have h := norm_clockRead_le t hw o w.2
      have hm : 0 ≤ max 1 ‖w.2‖ - 1 := sub_nonneg.mpr (le_max_left _ _)
      unfold A
      nlinarith only [h, hm, le_max_right (1:ℝ) ‖w.2‖,
        mul_nonneg (show 0 ≤ 1 + ‖o‖ by positivity) hm]
    have hmax : (max 1 ‖w.2‖)^n ≤ 1 + ‖w.2‖^n := by
      by_cases hh : ‖w.2‖ ≤ 1
      · rw [max_eq_left hh, one_pow]; exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _) 
      · rw [max_eq_right (le_of_not_ge hh)]; linarith
    have hpow : C * (1 + ‖clockRead t w.1 o w.2‖)^n ≤ C * A^n * (1 + ‖w.2‖^n) := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hzz n) hC).trans ?_
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hmax (by positivity)
    obtain ⟨h₀,h₁,h₂⟩ := hj y hy _
    exact ⟨h₀.trans hpow, h₁.trans hpow, h₂.trans hpow⟩

end

noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => X×X

set_option maxSynthPendingDepth 16 in
set_option synthInstance.maxSize 1024 in
theorem selectedBlock_C2 {a : ℝ} (t : ℝ→ℝ) (χ : ℝ → ℝ) (o : X)
    (w : ℝ → S → X)
    (htM : Measurable t) (ht : ∀ p∈Icc a (a+1), 0≤t p)
    (hχ₁ : ∀ p, χ p ≤ 1)
    (hW : ∀ p, ContDiff ℝ 3 (w p))
    (hD1 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (w q.1) q.2))
    (hD2 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (w q.1)) q.2))
    (hD3 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (fderiv ℝ (w q.1))) q.2))
    (hGrow : ∀ x : X, ∃ s ∈ 𝓝 x, ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧
      ∀ p ∈ Icc a (a+1), ∀ y ∈ s, ∀ z : X,
        ‖fderiv ℝ (w p) (y,z)‖ ≤ C*(1+‖z‖)^n ∧
        ‖fderiv ℝ (fderiv ℝ (w p)) (y,z)‖ ≤ C*(1+‖z‖)^n ∧
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (w p))) (y,z)‖ ≤ C*(1+‖z‖)^n) :
    ContDiff ℝ 2 (VisitGeneralSelectedField.selectedBlock w t a χ o) ∧
    (∀ x, Integrable (VisitGeneralSelectedField.retainedBlock w t o x)
      ((bumpLaw a χ).prod (stdGaussian X))) ∧
    (∀ x, fderiv ℝ (VisitGeneralSelectedField.selectedBlock w t a χ o) x =
      ∫ q, fderiv ℝ (fun y => VisitGeneralSelectedField.retainedBlock w t o y q) x
        ∂(bumpLaw a χ).prod (stdGaussian X)) := by
  have hS (q : ℝ × X) : ContDiff ℝ 2 (fun x => momentumField w x q) :=
    momentumBlock_C2 _ _ (hW _)
  have hM (x : X) : StronglyMeasurable (momentumField w x) ∧
      StronglyMeasurable (firstJet (momentumField w) x) ∧
      StronglyMeasurable (secondJet (momentumField w) x) := by
    let F := fun q : ℝ × X => (q.1,(x,q.2))
    have hF : Measurable F := by unfold F; fun_prop
    refine ⟨slot₀.continuous.comp_stronglyMeasurable (hD1.comp_measurable hF),?_,?_⟩
    · have he : firstJet (momentumField w) x =
          fun q => slot₁ (fderiv ℝ (fderiv ℝ (w q.1)) (F q).2) :=
        funext fun q => first_jet_formula _ _ _ ((hW _).of_le (by norm_num))
      rw [he]
      exact slot₁.continuous.comp_stronglyMeasurable (hD2.comp_measurable hF)
    · have he : secondJet (momentumField w) x =
          fun q => slot₂ (fderiv ℝ (fderiv ℝ (fderiv ℝ (w q.1))) (F q).2) :=
        funext fun q => second_jet_formula _ _ _ (hW _)
      rw [he]
      exact slot₂.continuous.comp_stronglyMeasurable (hD3.comp_measurable hF)
  have hG : ∀ x : X, ∃ s ∈ 𝓝 x, ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧
      ∀ p ∈ Icc a (a+1), ∀ y ∈ s, ∀ z : X,
        ‖momentumField w y (p,z)‖ ≤ C * (1+‖z‖)^n ∧
        ‖firstJet (momentumField w) y (p,z)‖ ≤ C * (1+‖z‖)^n ∧
        ‖secondJet (momentumField w) y (p,z)‖ ≤ C * (1+‖z‖)^n := by
    intro x
    obtain ⟨s,hs,C,n,hC,h⟩ := hGrow x
    refine ⟨s,hs,C,n,hC,?_⟩
    intro p hp y hy z
    obtain ⟨h₁,h₂,h₃⟩ := h p hp y hy z
    refine ⟨(slot₀_norm _).trans h₁,?_,?_⟩
    · change ‖fderiv ℝ (momentumBlock (w p) z) y‖ ≤ _
      rw [first_jet_formula (w p) z y ((hW p).of_le (by norm_num))]
      exact (slot₁_norm _).trans h₂
    · change ‖fderiv ℝ (fderiv ℝ (momentumBlock (w p) z)) y‖ ≤ _
      rw [second_jet_formula (w p) z y (hW p)]
      exact (slot₂_norm _).trans h₃

  let : IsFiniteMeasure (bumpLaw a χ) := (bumpLaw_subprobability a χ hχ₁).1
  obtain ⟨hD,_,hC,hI⟩ := actual_selected_clock_C2 (bumpLaw a χ) (stdGaussian X) t o (momentumField w)
    htM ((bumpLaw_supported a χ).mono ht) hS hM (fun x=>by
      obtain ⟨s,hs,C,n,hC,h⟩ := hG x
      exact ⟨s,hs,C,n,hC,(bumpLaw_supported a χ).mono h⟩)
  have he (x : X) : VisitGeneralSelectedField.retainedBlock w t o x =
      clockField t o (momentumField w) x := by
    funext q
    ext z
    rfl
  have hClock : VisitGeneralSelectedField.selectedBlock w t a χ o =
      clock (bumpLaw a χ) (stdGaussian X) t o (momentumField w) := by
    funext x
    unfold VisitGeneralSelectedField.selectedBlock clock
    rw [he]
  refine ⟨by rw [hClock]; exact hC,fun x=>by rw [he]; exact hI x,fun x=>?_⟩
  rw [hClock,(hD x).fderiv]
  have h' (q : ℝ×X) :
      (fun y=>VisitGeneralSelectedField.retainedBlock w t o y q) =
        (fun y=>clockField t o (momentumField w) y q) :=
    funext fun y=>congrFun (he y) q
  simp_rw [h',firstJet]

#print axioms selectedBlock_C2
end
end ColdStartV13.VisitGeneralSelectedSmooth
