import ColdStartV13.VisitOUPositionAdjoint
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Discharge the positional differentiation envelope from the
manuscript's uniform local polynomial bounds on the actual noisy
row. Every upper fixed row has an integrable Gaussian majorant. -/
namespace ColdStartV13.VisitOUPositionPolynomial
open MeasureTheory ProbabilityTheory Filter Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open ColdStartV13.VisitOUPositionAdjoint
open scoped ENNReal Topology
noncomputable section
variable {I : Type*} [Fintype I] 
local notation "Γ" => (stdGaussian (V I))

theorem observedPair_norm_le {t : ℝ} (ht : 0 ≤ t) (y z : V I) :
    ‖observedPair t (y,z)‖ ≤ ‖y‖+‖z‖ := by
  rw [observedPair_eq_ou ht]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (exp_pos _).le,
    abs_of_nonneg (sqrt_nonneg _)]
  refine add_le_add (mul_le_of_le_one_left (norm_nonneg _) ?_)
    (mul_le_of_le_one_left (norm_nonneg _) ?_)
  · simpa only [exp_zero] using exp_le_exp_of_le (neg_nonpos.mpr ht)
  · simpa only [sqrt_one] using sqrt_le_sqrt (sub_le_self (1:ℝ) (exp_pos (-2*t)).le)

set_option maxHeartbeats 270000 in
theorem selected_position_polynomial_envelope (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (a b : ℝ) (hρ : ∀ᵐ p ∂ρ, p ∈ Icc a b)
    (t χ : ℝ → ℝ) (htM : Measurable t) (hχM : Measurable χ)
    (ht : ∀ p ∈ Icc a b, 0 ≤ t p) (hχ : ∀ p ∈ Icc a b, |χ p| ≤ 1)
    (R : V I → ℝ → V I → ℝ) (hR : ∀ p o, Differentiable ℝ (fun z => R z p o))
    (y x : V I) {s : Set (V I)} (hs : s ∈ 𝓝 x)
    (hM : ∀ x' ∈ s, Measurable (fun z : ℝ×V I => R x' z.1 z.2))
    (hDM : Measurable (fun z : ℝ×V I => fderiv ℝ (fun x' => R x' z.1 z.2) x))
    {C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (hB : ∀ x' ∈ s, ∀ p ∈ Icc a b, ∀ o : V I,
      ‖R x' p o‖ ≤ C*(1+‖o‖)^n ∧
      ‖fderiv ℝ (fun z => R z p o) x'‖ ≤ C*(1+‖o‖)^n) :
    derivativeEnvelope (ρ.prod Γ) (projectedPositionRows χ t R y) x := by
  let σ := ρ.prod Γ
  let U := projectedPositionRows χ t R y
  let B := fun w : ℝ×V I => C*((1+‖y‖)+‖w.2‖)^n
  let O := fun w : ℝ×V I => observedPair (t w.1) (y,w.2)
  have hx := mem_of_mem_nhds hs
  have hTM : Measurable (fun w : ℝ×V I => t w.1) := htM.comp measurable_fst
  have hO : Measurable O := by unfold O observedPair clock; fun_prop
  let Y := fun w : ℝ×V I => (w.1,O w)
  have hY : Measurable Y := measurable_fst.prodMk hO
  have hm (x' : V I) (hx' : x' ∈ s) : Measurable (U x') :=
    (hχM.comp measurable_fst).mul ((hM x' hx').comp hY)
  have hEq (x' : V I) (w : ℝ×V I) :
      fderiv ℝ (fun z => U z w) x' =
        χ w.1 • fderiv ℝ (fun z => R z w.1 (O w)) x' :=
    ((hR _ _ x').hasFDerivAt.const_mul (χ w.1)).fderiv
  have hmD : AEStronglyMeasurable (fun w => fderiv ℝ (fun z => U z w) x) σ := by
    simp_rw [hEq]
    exact ((hχM.comp measurable_fst).smul (hDM.comp hY)).aestronglyMeasurable
  have hLp : MemLp (id : V I→V I) n Γ := IsGaussian.memLp_id _ _ (by simp)
  have hL : Integrable (fun z : V I => C*((1+‖y‖)+‖z‖)^n) Γ := by
    have hL := (memLp_const (μ:=Γ) (p:=(n:ℝ≥0∞)) (1+‖y‖)).add hLp.norm
    refine ((hL.integrable_norm_pow' (p:=n)).const_mul C).congr ?_
    exact ae_of_all _ fun z => by
      change C*‖(1+‖y‖)+‖z‖‖^n = _
      rw [Real.norm_of_nonneg (by positivity)]
  have hBI : Integrable B σ := hL.comp_snd ρ
  have hp : ∀ᵐ w : ℝ×V I ∂σ, w.1 ∈ Icc a b :=
    (measurePreserving_fst (μ:=ρ) (ν:=Γ)).quasiMeasurePreserving.ae hρ
  have hBoth : ∀ᵐ w : ℝ×V I ∂σ, ∀ x' ∈ s,
      ‖U x' w‖ ≤ B w ∧ ‖fderiv ℝ (fun z => U z w) x'‖ ≤ B w := by
    filter_upwards [hp] with w hw x' hx'
    have hOBound : ‖O w‖ ≤ ‖y‖+‖w.2‖ := observedPair_norm_le (ht w.1 hw) y w.2
    have hMono : C*(1+‖O w‖)^n ≤ B w := by
      change _ ≤ C*((1+‖y‖)+‖w.2‖)^n
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) _) hC
    have hR' := hB x' hx' w.1 hw (O w)
    change ‖χ w.1*R x' w.1 (O w)‖ ≤ B w ∧ _
    simp only [norm_mul,hEq,norm_smul,Real.norm_eq_abs (χ w.1)]
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) (hχ w.1 hw)).trans (hR'.1.trans hMono),
      (mul_le_of_le_one_left (norm_nonneg _) (hχ w.1 hw)).trans (hR'.2.trans hMono)⟩
  exact ⟨s,B,hs,Filter.eventually_of_mem hs (fun x' hx' => (hm x' hx').aestronglyMeasurable),
    hBI.mono' (hm x hx).aestronglyMeasurable (hBoth.mono (fun w hw => (hw x hx).1)),
    hmD,hBI,hBoth.mono (fun w hw x' hx' => (hw x' hx').2)⟩

end
end ColdStartV13.VisitOUPositionPolynomial

open ColdStartV13.VisitOUPositionPolynomial
#print axioms selected_position_polynomial_envelope
