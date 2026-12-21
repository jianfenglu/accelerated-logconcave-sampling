import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Taylor recursion for the coupled row equation in Appendix A

The actual, symmetric normalized Fréchet jet is a genuine analytic
expansion, not an arbitrary choice of multilinear power series.
Composition in the implicit row equation is the exact sum over ordered
compositions followed by a normalized average over slot permutations.
-/

namespace ColdStartV13.ImplicitRowTaylor

open scoped ContDiff
open Filter Function Finset

noncomputable section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- The canonical normalized actual Fréchet coefficients. -/
def jet (f : E → F) (x : E) : FormalMultilinearSeries ℝ E F :=
  fun k => (↑(k.factorial) : ℝ)⁻¹ • iteratedFDeriv ℝ k f x

theorem iteratedFDeriv_eq_perm_sum {f : E → F} {p : FormalMultilinearSeries ℝ E F} {x : E}
    (h : HasFPowerSeriesAt f p x) (n : ℕ) :
    iteratedFDeriv ℝ n f x = ∑ σ : Equiv.Perm (Fin n), (p n).domDomCongr σ := by
  obtain ⟨r, hr⟩ := h
  ext v
  simp only [_root_.sum_apply, ContinuousMultilinearMap.domDomCongr_apply]
  exact hr.iteratedFDeriv_eq_sum_of_completeSpace v

/-- Analytic expansion in actual normalized symmetric Taylor
coefficients. Radius does not decrease on symmetrizing a given expansion. -/
theorem hasFPowerSeriesAt_jet {f : E → F} {x : E} (hf : AnalyticAt ℝ f x) :
    HasFPowerSeriesAt f (jet f x) x := by
  obtain ⟨p,r,hr⟩ := hf
  have hn (n : ℕ) : ‖jet f x n‖ ≤ ‖p n‖ := by
    have hpos : 0 < (n.factorial:ℝ) := by positivity
    rw [jet,norm_smul,Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
      iteratedFDeriv_eq_perm_sum ⟨r,hr⟩]
    calc
      _ ≤ (n.factorial:ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ‖(p n).domDomCongr σ‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hpos.le)
      _ = _ := by
        simp only [ContinuousMultilinearMap.norm_domDomCongr, sum_const, card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  refine ⟨r, hr.r_le.trans (FormalMultilinearSeries.radius_le_of_le hn), hr.r_pos, ?_⟩
  intro y hy
  have he (n : ℕ) : jet f x n (fun _ => y) = p n (fun _ => y) := by
    have hpos : 0 < (n.factorial:ℝ) := by positivity
    simp only [jet,smul_apply,iteratedFDeriv_eq_perm_sum ⟨r,hr⟩,
      _root_.sum_apply,ContinuousMultilinearMap.domDomCongr_apply,
      sum_const,card_univ,Fintype.card_perm,Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact inv_smul_smul₀ hpos.ne' _
  simpa only [he] using hr.hasSum hy

/-- Exact iterated Fréchet chain rule in the ordinary coefficient
normalization used by the source's power-series majorant. -/
theorem jet_comp_apply {f : E → F} {g : F → G} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g (f x)) (n : ℕ) (v : Fin n → E) :
    jet (g ∘ f) x n v = (n.factorial:ℝ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin n), ∑ c : Composition n,
        (jet g (f x)).compAlongComposition (jet f x) c (v ∘ σ) := by
  have h := (hasFPowerSeriesAt_jet hg).comp (hasFPowerSeriesAt_jet hf)
  simp only [jet,smul_apply,iteratedFDeriv_eq_perm_sum h,
    _root_.sum_apply,ContinuousMultilinearMap.domDomCongr_apply,
    FormalMultilinearSeries.comp]
  rfl

variable {ι : Type*} [Fintype ι]

/-- Exact nonlinear Fréchet Taylor formula for each row of the actual
implicit displacement. The premises are the function equation and the
smoothness established for contracted row maps. No norm recurrence is
presumed here. -/
theorem coupled_jet_apply (A : ι → ι → ℝ) (f : ι → F → F)
    (Y d : E → (ι → F))
    (hY : ContDiff ℝ ω Y) (hf : ∀ j, ContDiff ℝ ω (f j))
    (h : ∀ x i, Y x i-d x i = ∑ j, A i j • f j (Y x j))
    (i : ι) (x : E) (n : ℕ) (v : Fin n → E) :
    jet (fun x => Y x i-d x i) x n v =
      ∑ j, A i j • ((n.factorial:ℝ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin n), ∑ c : Composition n,
          (jet (f j) (Y x j)).compAlongComposition (jet (fun x => Y x j) x) c (v ∘ σ)) := by
  have hYj (j : ι) : ContDiff ℝ ω (fun x => Y x j) := contDiff_pi.mp hY j
  have hc (j : ι) : ContDiff ℝ ω ((f j) ∘ (fun x => Y x j)) := (hf j).comp (hYj j)
  have he : (fun x => Y x i-d x i) = fun x => ∑ j, A i j • ((f j) ∘ (fun x => Y x j)) x :=
    funext fun x => h x i
  rw [he]
  simp only [jet, smul_apply]
  rw [iteratedFDeriv_fun_sum_apply]
  · simp only [_root_.sum_apply, smul_sum]
    apply sum_congr rfl
    intro j _
    rw [iteratedFDeriv_const_smul_apply' ((hc j).of_le (by simp)).contDiffAt, smul_apply,
      smul_comm ((n.factorial:ℝ)⁻¹)]
    have H := jet_comp_apply ((hYj j).contDiffAt (x := x)).analyticAt
      ((hf j).contDiffAt (x := Y x j)).analyticAt n v
    simpa only [jet, smul_apply, smul_sum] using congrArg (A i j • ·) H
  · intro j _
    exact ((hc j).const_smul (A i j) |>.of_le (by simp)).contDiffAt

end
end ColdStartV13.ImplicitRowTaylor
