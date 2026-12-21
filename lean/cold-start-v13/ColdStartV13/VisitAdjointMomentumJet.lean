import ColdStartV13.VisitActualAdjointClock
import ColdStartV13.VisitPositionClockMarker
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace ColdStartV13.VisitAdjointMomentumJet
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 1024

open ContinuousLinearMap
open scoped ContDiff
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "S" => (X × X)
local notation "Op" => (X →L[ℝ] X)
local notation "D1" => (S →L[ℝ] X)
local notation "D2" => (S →L[ℝ] D1)
local notation "D3" => (S →L[ℝ] D2)
local notation "A1" => (X →L[ℝ] Op)
local notation "A2" => (X →L[ℝ] A1)

def slot₀ : D1 →L[ℝ] Op := (compL ℝ X S X).flip (inr ℝ X X)

def slot₁ : D2 →L[ℝ] A1 :=
  (compL ℝ X D1 Op slot₀).comp ((compL ℝ X S D1).flip (inl ℝ X X))

def slot₂ : D3 →L[ℝ] A2 :=
  (compL ℝ X D2 A1 slot₁).comp ((compL ℝ X S D2).flip (inl ℝ X X))

def momentumBlock (w : S → X) (o x : X) : Op := slot₀ (fderiv ℝ w (x,o))

theorem first_jet_formula (w : S → X) (o x : X) (hW : ContDiff ℝ 2 w) :
    fderiv ℝ (momentumBlock w o) x = slot₁ (fderiv ℝ (fderiv ℝ w) (x,o)) := by
  have hP : HasFDerivAt (fun y : X => (y,o)) (inl ℝ X X) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const o x)
  have hW' := (hW.fderiv_right (m:=1) (by norm_num)).differentiable_one (x,o)
  exact (slot₀.hasFDerivAt.comp x (hW'.hasFDerivAt.comp x hP)).fderiv

theorem second_jet_formula (w : S → X) (o x : X) (hW : ContDiff ℝ 3 w) :
    fderiv ℝ (fderiv ℝ (momentumBlock w o)) x =
      slot₂ (fderiv ℝ (fderiv ℝ (fderiv ℝ w)) (x,o)) := by
  have hP : HasFDerivAt (fun y : X => (y,o)) (inl ℝ X X) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const o x)
  have hW₂ := hW.fderiv_right (m:=2) (by norm_num)
  have hW₃ := (hW₂.fderiv_right (m:=1) (by norm_num)).differentiable_one (x,o)
  rw [funext fun y => first_jet_formula w o y (hW.of_le (by norm_num))]
  exact (slot₁.hasFDerivAt.comp x (hW₃.hasFDerivAt.comp x hP)).fderiv

theorem momentumBlock_C2 (w : S → X) (o : X) (hW : ContDiff ℝ 3 w) :
    ContDiff ℝ 2 (momentumBlock w o) := by
  exact slot₀.contDiff.comp ((hW.fderiv_right (m:=2) (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const))

theorem slot₀_norm (D : D1) : ‖slot₀ D‖ ≤ ‖D‖ := by
  apply (slot₀ D).opNorm_le_bound (norm_nonneg _)
  intro z
  change ‖D (0,z)‖ ≤ _
  simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using D.le_opNorm (0,z)

theorem slot₁_norm (D : D2) : ‖slot₁ D‖ ≤ ‖D‖ := by
  apply (slot₁ D).opNorm_le_bound (norm_nonneg _)
  intro u
  change ‖slot₀ (D (u,0))‖ ≤ ‖D‖ * ‖u‖
  exact (slot₀_norm _).trans (by
    simpa only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] using D.le_opNorm (u,0))

theorem slot₂_norm (D : D3) : ‖slot₂ D‖ ≤ ‖D‖ := by
  apply (slot₂ D).opNorm_le_bound (norm_nonneg _)
  intro u
  change ‖slot₁ (D (u,0))‖ ≤ ‖D‖ * ‖u‖
  exact (slot₁_norm _).trans (by
    simpa only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] using D.le_opNorm (u,0))

end
end ColdStartV13.VisitAdjointMomentumJet


namespace ColdStartV13.VisitAdjointMomentumJet
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 1024

open MeasureTheory ProbabilityTheory Filter Set
open VisitParametricSecondJet VisitDerivativeBump
open ColdStartV13.VisitActualAdjointClock (literalClock actual_literal_selected_clock_C2
  clock clockField actual_selected_window_C2 clock_eq_literal)
open scoped Topology ContDiff
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

local notation "S" => (X × X)
local notation "D1" => (S →L[ℝ] X)
local notation "D2" => (S →L[ℝ] D1)
local notation "D3" => (S →L[ℝ] D2)

def momentumField (w : ℝ → S → X) (x : X) (q : ℝ × X) : X →L[ℝ] X :=
  momentumBlock (w q.1) q.2 x

theorem gaussian_momentumBlock_clock_C2 {c a v : ℝ} (χ : ℝ → ℝ) (o : X)
    (w : ℝ → S → X) (γ : Measure X) [IsGaussian γ]
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a) (hv : v ∈ Icc (a+2) (a+3))
    (hχM : Measurable χ) (hχ₀ : ∀ p, 0 ≤ χ p) (hχ₁ : ∀ p, χ p ≤ 1)
    (hW : ∀ p, ContDiff ℝ 3 (w p))
    (hD1 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (w q.1) q.2))
    (hD2 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (w q.1)) q.2))
    (hD3 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (fderiv ℝ (w q.1))) q.2))
    (hGrow : ∀ x : X, ∃ s ∈ 𝓝 x, ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧
      ∀ p ∈ Icc a (a+1), ∀ y ∈ s, ∀ z : X,
        ‖fderiv ℝ (w p) (y,z)‖ ≤ C*(1+‖z‖)^n ∧
        ‖fderiv ℝ (fderiv ℝ (w p)) (y,z)‖ ≤ C*(1+‖z‖)^n ∧
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (w p))) (y,z)‖ ≤ C*(1+‖z‖)^n) :
    ContDiff ℝ 2 (literalClock a c v χ γ o (momentumField w)) ∧
    ContDiff ℝ 2 (clock (bumpLaw a χ) γ c v o (momentumField w)) := by
  have hS (q : ℝ × X) : ContDiff ℝ 2 (fun x => momentumField w x q) :=
    momentumBlock_C2 _ _ (hW _)
  have hM (x : X) : StronglyMeasurable (momentumField w x) ∧
      StronglyMeasurable (firstJet (momentumField w) x) ∧
      StronglyMeasurable (secondJet (momentumField w) x) := by
    let F := fun q : ℝ × X => (q.1,(x,q.2))
    have hF : Measurable F := by unfold F; fun_prop
    refine ⟨(slot₀ (X:=X)).continuous.comp_stronglyMeasurable (hD1.comp_measurable hF),?_,?_⟩
    · have he : firstJet (momentumField w) x =
          fun q => slot₁ (fderiv ℝ (fderiv ℝ (w q.1)) (F q).2) :=
        funext fun q => first_jet_formula _ _ _ ((hW _).of_le (by norm_num))
      rw [he]
      exact (slot₁ (X:=X)).continuous.comp_stronglyMeasurable (hD2.comp_measurable hF)
    · have he : secondJet (momentumField w) x =
          fun q => slot₂ (fderiv ℝ (fderiv ℝ (fderiv ℝ (w q.1))) (F q).2) :=
        funext fun q => second_jet_formula _ _ _ (hW _)
      rw [he]
      exact (slot₂ (X:=X)).continuous.comp_stronglyMeasurable (hD3.comp_measurable hF)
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
  obtain ⟨_,_,hC,hI⟩ := actual_selected_window_C2 (bumpLaw a χ) γ o (momentumField w) hc₀ hc₁ ha hv
    (bumpLaw_supported a χ) hS hM hG
  have hEq : clock (bumpLaw a χ) γ c v o (momentumField w) =
      literalClock a c v χ γ o (momentumField w) := funext fun x =>
        clock_eq_literal a c v χ γ o (momentumField w) x hχM hχ₀ hχ₁ (hI x)
  exact ⟨hEq ▸ hC, hC⟩

end
end ColdStartV13.VisitAdjointMomentumJet


namespace ColdStartV13.VisitAdjointMomentumJet

open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.GaussianSobolev (V)
open VisitPositionClockMarker (selectedBlock)
open scoped Topology ContDiff
noncomputable section
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 1024
variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "X" => V I
local notation "S" => (X × X)

omit [DecidableEq I] in
theorem source_selectedBlock_C2 {c a v : ℝ} (χ : ℝ → ℝ) (o : X)
    (w : ℝ → S → X)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a) (hv : v ∈ Icc (a+2) (a+3))
    (hχM : Measurable χ) (hχ₀ : ∀ p, 0 ≤ χ p) (hχ₁ : ∀ p, χ p ≤ 1)
    (hW : ∀ p, ContDiff ℝ 3 (w p))
    (hD1 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (w q.1) q.2))
    (hD2 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (w q.1)) q.2))
    (hD3 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (fderiv ℝ (w q.1))) q.2))
    (hGrow : ∀ x : X, ∃ s ∈ 𝓝 x, ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧
      ∀ p ∈ Icc a (a+1), ∀ y ∈ s, ∀ z : X,
        ‖fderiv ℝ (w p) (y,z)‖ ≤ C*(1+‖z‖)^n ∧
        ‖fderiv ℝ (fderiv ℝ (w p)) (y,z)‖ ≤ C*(1+‖z‖)^n ∧
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (w p))) (y,z)‖ ≤ C*(1+‖z‖)^n) :
    ContDiff ℝ 2 (selectedBlock w c a v χ o) := by
  have h := (gaussian_momentumBlock_clock_C2 χ o w (stdGaussian X)
    hc₀ hc₁ ha hv hχM hχ₀ hχ₁ hW hD1 hD2 hD3 hGrow).2
  have he : selectedBlock w c a v χ o =
      VisitActualAdjointClock.clock (VisitDerivativeBump.bumpLaw a χ) (stdGaussian X) c v o
        (momentumField w) := by
    funext x
    apply integral_congr_ae
    exact ae_of_all _ (fun q => by
      apply ContinuousLinearMap.ext
      intro z
      rfl)
  rw [he]
  exact h

end
end ColdStartV13.VisitAdjointMomentumJet


