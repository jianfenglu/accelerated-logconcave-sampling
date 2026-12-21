import ColdStartV13.VisitFreshSlopeBudget
import ColdStartV13.VisitFreshTapeJets
import ColdStartV13.VisitFreshThirdCalculus
namespace ColdStartV13.VisitFreshChartPrices
open scoped ContDiff
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
def unscale (r : ℝ) : X×E →L[ℝ] X×E :=
  (r⁻¹ • ContinuousLinearMap.fst ℝ X E).prod (ContinuousLinearMap.snd ℝ X E)
theorem unscale_norm {r : ℝ} (hr : 0<r) (hr1 : r≤1) : ‖unscale (X:=X) (E:=E) r‖≤r⁻¹ := by
  have h₁ : 1≤r⁻¹ := (one_le_inv₀ hr).mpr hr1
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le)
  intro z
  change max ‖r⁻¹ • z.1‖ ‖z.2‖≤_
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  exact max_le (mul_le_mul_of_nonneg_left (norm_fst_le z) (inv_nonneg.mpr hr.le))
    ((norm_snd_le z).trans (le_mul_of_one_le_left (norm_nonneg _) h₁))

theorem unscale_jet {r : ℝ} (hr : 0<r) (hr1 : r≤1) (f : X×E→E)
    (hf : ContDiff ℝ ω f) (z : X×E) (n : ℕ) (C : ℝ)
    (cap : ‖iteratedFDeriv ℝ n f (unscale r z)‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (f ∘ unscale r) z‖ ≤ C*(r⁻¹)^n := by
  let P := unscale (X:=X) (E:=E) r
  rw [P.iteratedFDeriv_comp_right hf z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul cap (pow_le_pow_left₀ (norm_nonneg _) (unscale_norm hr hr1) _)
    (by positivity) ((norm_nonneg _).trans cap)

theorem tape_fderiv_budget (f : X×E→E) (hf : Differentiable ℝ f) (p : X×E) (c : ℝ)
    (hfc : ‖fderiv ℝ f p‖≤c) :
    ‖fderiv ℝ (fun a=>a+f (p.1,a)) p.2 - 1‖ ≤ c := by
  let I := ContinuousLinearMap.inr ℝ X E
  have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun a => by simp [I])
  have hi : HasFDerivAt (fun a : E=>(p.1,a)) I p.2 :=
    (hasFDerivAt_const (x:=p.2) p.1).prodMk (hasFDerivAt_id _)
  have hd := ((hf p).hasFDerivAt.comp p.2 hi)
  change ‖fderiv ℝ (id + f ∘ fun a => (p.1,a)) p.2 - 1‖≤c
  rw [((hasFDerivAt_id p.2).add hd).fderiv]
  change ‖1+(fderiv ℝ f p).comp I-1‖≤c
  rw [add_sub_cancel_left]
  exact ((fderiv ℝ f p).opNorm_comp_le I).trans
    ((mul_le_mul_of_nonneg_left hI (norm_nonneg _)).trans (by simpa using hfc))
theorem forward_prices (f : X×E→E) (hf : ContDiff ℝ 3 f) (p : X×E) :
    let ψ := fun z : X×E=>z.2+f z
    ‖fderiv ℝ ψ p‖≤1+‖fderiv ℝ f p‖ ∧
    ‖fderiv ℝ (fderiv ℝ ψ) p‖=‖iteratedFDeriv ℝ 2 f p‖ ∧
    iteratedFDeriv ℝ 3 ψ p=iteratedFDeriv ℝ 3 f p := by
  intro ψ
  let S := ContinuousLinearMap.snd ℝ X E
  have hd := hf.differentiable (by norm_num : (3:ℕ∞ω)≠0)
  have he : fderiv ℝ ψ = fun z=>S+fderiv ℝ f z := by
    funext z; exact (S.hasFDerivAt.add (hd z).hasFDerivAt).fderiv
  constructor
  · rw [he]; exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.norm_snd_le ℝ X E) le_rfl)
  constructor
  · rw [he]
    change ‖fderiv ℝ ((fun _ : X×E=> S) + fderiv ℝ f) p‖= _
    rw [((hasFDerivAt_const (x:=p) S).add (((hf.fderiv_right (m:=2) (by norm_num)).differentiable (by norm_num : (2:ℕ∞ω)≠0) p).hasFDerivAt)).fderiv,zero_add,←norm_iteratedFDeriv_one (fderiv ℝ f),norm_iteratedFDeriv_fderiv]
  · change iteratedFDeriv ℝ 3 ((S : X×E→E)+f) p=_
    rw [iteratedFDeriv_add_apply S.contDiff.contDiffAt hf.contDiffAt,VisitFreshThirdCalculus.third_linear_zero,zero_add]
#print axioms forward_prices
#print axioms unscale_jet
#print axioms tape_fderiv_budget
end
end ColdStartV13.VisitFreshChartPrices