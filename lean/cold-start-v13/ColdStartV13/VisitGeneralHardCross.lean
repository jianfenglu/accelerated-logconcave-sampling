import ColdStartV13.VisitHardSourceWindow
import ColdStartV13.VisitGeneralHardMarkPrice
namespace ColdStartV13.VisitGeneralHardCross
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitMomentumForm
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.GaussianGibbsIBP
open ColdStartV13.OUGradientBudget ColdStartV13.VisitHardMarkPrice
open ColdStartV13.VisitHardGibbsForm ColdStartV13.VisitHardCorrectionWindow
open scoped RealInnerProductSpace MeasureTheory ProbabilityTheory
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => X×X
local notation "Ω" => X×(X×X)
local notation "Γ" => stdGaussian X


open ColdStartV13.VisitHardSourceWindow (GibbsSection nonneg_price fibre_correction roots_budget)
open ColdStartV13.VisitGeneralGainClock
set_option maxHeartbeats 750000
theorem source_window_correction (ν : Measure X) [IsProbabilityMeasure ν]
    (κ : Kernel X X) [IsMarkovKernel κ] {gain dg : ℝ→ℝ} {a v m : ℝ} (wg : Window gain dg a v m)
    (htM : Measurable (time gain v)) {R : ℝ} (hR : 10≤R) (ρ : ℝ→X→Measure X)
    (hLo : ∀ p ∈ Set.Icc a (a+1), ∀ x, ρ p x = ((κ x).prod Γ).map (observedPair (time gain v p)))
    (L : ℝ→S→ℝ) (N : X→Y→L[ℝ]X) (hN : ∀ x, ‖N x‖≤1)
    (f : ℝ→S→Y) (Fhi : S→Y) (Uhi : S→X) (hfP : VisitGeneralActualEasyRead.ProjectedMark ν κ a (time gain v) Fhi f)
    (huP : VisitGeneralActualEasyRead.ProjectedMark ν κ a (time gain v) Uhi (fun p => posScore (L p)))
    (hfV : Measurable (fun s : ℝ×S => ‖f s.1 s.2‖^2))
    (hfD : Measurable (fun s : ℝ×S => jac (fun o => f s.1 (s.2.1,o)) s.2.2))
    (huV : Measurable (fun s : ℝ×S => ‖posScore (L s.1) s.2‖^2))
    (huD : Measurable (fun s : ℝ×S => jac (fun o => posScore (L s.1) (s.2.1,o)) s.2.2)) :
    let ζ := (volume : Measure ℝ).restrict (Set.Icc a (a+1))
    let π₀ := ζ.prod ν
    let U := fun p x o => posScore (L p) (x,o)
    let Q := fun p x o => momentumBlock (momScore (L p)) (x,o)
    let F := fun p x o => f p (x,o)
    let NF := fun p x o => N x (F p x o)
    let B := fun (s : ℝ×X) => ∫ o, |⟪NF s.1 s.2 o,Q s.1 s.2 o (U s.1 s.2 o)⟫_ℝ| ∂ρ s.1 s.2
    (∀ᵐ s ∂π₀, Nonempty (GibbsSection (ρ s.1 s.2) (Q s.1 s.2) R)) →
    (∀ᵐ s ∂π₀, ContDiff ℝ 2 (F s.1 s.2) ∧ ContDiff ℝ 2 (U s.1 s.2) ∧
      Integrable (fun o => ‖F s.1 s.2 o‖^2) (ρ s.1 s.2) ∧ Integrable (jac (F s.1 s.2)) (ρ s.1 s.2) ∧
      ∀ T∈({NF s.1 s.2,U s.1 s.2} : Set (X→X)),
        Integrable (fun o => ⟪T o,Q s.1 s.2 o (T o)⟫_ℝ) (ρ s.1 s.2) ∧
        Integrable (fun o => ‖T o‖^2) (ρ s.1 s.2) ∧ Integrable (jac T) (ρ s.1 s.2)) →
    AEStronglyMeasurable B π₀ →
    Integrable B π₀ ∧ (∫ s, B s ∂π₀) ≤
      (1+4*R+v^2/m/2)*√(∫ z,‖Fhi z‖^2 ∂ν ⊗ₘ κ)*√(∫ z,‖Uhi z‖^2 ∂ν ⊗ₘ κ) := by
  intro ζ π₀ U Q F NF B hsec hS hM
  let PF := price ρ R f
  let PU := price ρ R (fun p => posScore (L p))
  obtain ⟨hPF,hPFC⟩ := VisitGeneralHardMarkPrice.observed_mark_price ν κ Fhi f hfP.highMeas hfP.highL2 wg htM (by linarith : 0≤R) ρ hLo hfV hfD hfP.fibreCont hfP.condExp
  obtain ⟨hPU,hPUC⟩ := VisitGeneralHardMarkPrice.observed_mark_price ν κ Uhi (fun p => posScore (L p)) huP.highMeas huP.highL2 wg htM (by linarith : 0≤R) ρ hLo huV huD huP.fibreCont huP.condExp
  have hnB (s : ℝ×X) : 0 ≤ B s := integral_nonneg fun o => abs_nonneg _
  have hfac : 0≤1+4*R := by linarith
  have hnF : ∀ᵐ s ∂π₀, 0≤PF s := ae_of_all _ (nonneg_price ρ hfac f)
  have hnU : ∀ᵐ s ∂π₀, 0≤PU s := ae_of_all _ (nonneg_price ρ hfac (fun p => posScore (L p)))
  have hpoint : ∀ᵐ s ∂π₀, |B s| ≤ √(PF s)*√(PU s) := by
    filter_upwards [hS,hsec] with s h hs
    obtain ⟨hf,hu,hFi,hFj,hi⟩ := h
    obtain ⟨sec⟩ := hs
    rw [abs_of_nonneg (hnB s)]
    exact fibre_correction (ρ s.1 s.2) (Q s.1 s.2) R R hR le_rfl sec (N s.2) (hN s.2)
      (F s.1 s.2) (U s.1 s.2) hf hu hFi hFj hi
  obtain ⟨hBI,hcap⟩ := sqrt_budget π₀ PF PU B hM hPF hPU hnF hnU hpoint
  refine ⟨hBI,?_⟩
  have he : (fun s => |B s|) = B := funext fun s => abs_of_nonneg (hnB s)
  rw [he] at hcap
  have hcst : 0≤1+4*R+v^2/m/2 := by
    have hm := wg.rate
    have hr : 0≤R := by linarith
    positivity
  exact hcap.trans (roots_budget hcst hPFC hPUC)
end
end ColdStartV13.VisitGeneralHardCross
#print axioms ColdStartV13.VisitGeneralHardCross.source_window_correction
