import ColdStartV13.VisitStackFiniteJetEnvelope

namespace ColdStartV13.VisitStackBoundedJetLinear
open ContinuousLinearMap
open ColdStartV13.VisitStackFiniteJetEnvelope
open scoped ContDiff
noncomputable section
variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem linear (F : X→L[ℝ]Y) (n : ℕ) : Bounded F n := by
  refine ⟨max 1 ‖F‖,le_max_left _ _,?_⟩
  intro k hk _ x
  cases k with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_one,F.fderiv]
      exact le_max_right _ _
    | succ j =>
      rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.norm_map,
        show fderiv ℝ (F:X→Y)=(fun _=>F) from funext (fun _=>F.fderiv),
        iteratedFDeriv_succ_const,Pi.zero_apply]
      apply ContinuousMultilinearMap.opNorm_le_bound (zero_le_one.trans (le_max_left _ _))
      intro v
      rw [_root_.zero_apply,norm_zero]
      exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Finset.prod_nonneg fun i _ => norm_nonneg _)

theorem add {f g : X→Y} {n : ℕ} (hf : ContDiff ℝ ω f) (hg : ContDiff ℝ ω g)
    (hfB : Bounded f n) (hgB : Bounded g n) : Bounded (f+g) n := by
  obtain ⟨C,hC,hFB⟩ := hfB
  obtain ⟨D,hD,hGB⟩ := hgB
  refine ⟨C+D,by linarith,?_⟩
  intro k hk hk' x
  rw [iteratedFDeriv_add (hf.of_le (by simp)) (hg.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (hFB k hk hk' x) (hGB k hk hk' x))

theorem pair {f : X→Y} {g : X→Z} {n : ℕ} (hf : ContDiff ℝ ω f) (hg : ContDiff ℝ ω g)
    (hfB : Bounded f n) (hgB : Bounded g n) : Bounded (fun x=>(f x,g x)) n := by
  obtain ⟨A,hA,hFB⟩ := hfB
  obtain ⟨B,hB,hGB⟩ := hgB
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro k hk hk' x
  rw [iteratedFDeriv_prodMk hf.contDiffAt hg.contDiffAt (by simp : (k:ℕ∞ω)≤ω),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hFB k hk hk' x) (hGB k hk hk' x)

#print axioms linear
#print axioms add
#print axioms pair
end
end ColdStartV13.VisitStackBoundedJetLinear
