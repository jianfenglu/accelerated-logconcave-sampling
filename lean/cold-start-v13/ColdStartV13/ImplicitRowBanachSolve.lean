import ColdStartV13.ImplicitRowMap

/-!
# Actual analytic small-feedback solve in a Banach space

The compact continuous-path space of the continuum source is a
Banach space. Once its bounded feedback is built, inverse function
smoothness applies to the genuine fixed point, not a finite row
approximation or a presumed implicit jet.
-/

namespace ColdStartV13.ImplicitRowBanachSolve

open Filter Function Set
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

theorem contraction (G : E→E) {c : NNReal} (hG : LipschitzWith c G) (hc : c<1) (d : E) :
    ContractingWith c (fun v=>d+G v) := by
  refine ⟨hc,LipschitzWith.of_dist_le_mul (fun x y=>?_ )⟩
  rw [dist_add_left]
  exact hG.dist_le_mul x y

variable [CompleteSpace E]

def solve (G : E→E) {c : NNReal} (hG : LipschitzWith c G) (hc : c<1) (d : E) : E :=
  ContractingWith.fixedPoint _ (contraction G hG hc d)

omit [CompleteSpace E] in
def residual (G : E→E) (v : E) := v-G v

theorem solve_eq (G : E→E) {c : NNReal} (hG : LipschitzWith c G) (hc : c<1) (d : E) :
    solve G hG hc d=d+G (solve G hG hc d) :=
  (contraction G hG hc d).fixedPoint_isFixedPt.eq.symm

theorem solve_residual (G : E→E) {c : NNReal} (hG : LipschitzWith c G) (hc : c<1) (v : E) :
    solve G hG hc (residual G v)=v := by
  symm
  apply (contraction G hG hc (residual G v)).fixedPoint_unique
  exact sub_add_cancel _ _

theorem residual_solve (G : E→E) {c : NNReal} (hG : LipschitzWith c G) (hc : c<1) (d : E) :
    residual G (solve G hG hc d)=d :=
  sub_eq_iff_eq_add.mpr (solve_eq G hG hc d)

variable [NormedSpace ℝ E]

theorem solve_contDiff (G : E→E) {c : NNReal} {n : ℕ∞ω}
    (hG : LipschitzWith c G) (hc : c<1) (hA : ContDiff ℝ n G) (hn : n≠0) :
    ContDiff ℝ n (solve G hG hc) := by
  apply contDiff_iff_contDiffAt.mpr
  intro d
  let v := solve G hG hc d
  let B := fderiv ℝ G v
  have hder : HasFDerivAt G B v := (hA.differentiable hn v).hasFDerivAt
  have hnb : ‖B‖<1 := (hder.le_of_lipschitz hG).trans_lt hc
  let e : E≃L[ℝ]E := ContinuousLinearEquiv.ofUnit (isUnit_one_sub_of_norm_lt_one hnb).unit
  have he : (e : E→L[ℝ]E)=1-B := (isUnit_one_sub_of_norm_lt_one hnb).unit_spec
  have hres : HasFDerivAt (residual G) (e : E→L[ℝ]E) v := by
    rw [he]
    exact (hasFDerivAt_id v).sub hder
  have hRc : ContDiffAt ℝ n (residual G) v := (contDiff_id.sub hA).contDiffAt
  have hu := (hRc.hasStrictFDerivAt' hres hn).localInverse_unique
    (g:=solve G hG hc) (Eventually.of_forall (solve_residual G hG hc))
  have hs := (hRc.to_localInverse hres hn).congr_of_eventuallyEq hu
  exact (residual_solve G hG hc d) ▸ hs

end
end ColdStartV13.ImplicitRowBanachSolve
