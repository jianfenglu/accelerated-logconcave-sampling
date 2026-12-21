import ColdStartV13.VisitStackTapeIso
import ColdStartV13.VisitStackMixedScale
import ColdStartV13.VisitStackArrayScale
import ColdStartV13.VisitStackProgramRegularity

namespace ColdStartV13.VisitStackNativeDisplacementCap
open ContinuousLinearMap
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackDisplacement
open scoped ContDiff NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ}

/-- Mixed input price implies the same contraction bound for the
physical unscaled displacement. Both insertions are contractions
in the actual max-product norm; no reciprocal radius appears. -/
theorem native_lip (R : Radii n) (P : Program E n) (hR : unitRadii R) {T : NNReal}
    (h : LipschitzWith T (mixedDisp R P)) :
    LipschitzWith T (fun z : E×Array E n=>observedArray P z-z.2) := by
  let A := Array E n
  let S : A→L[ℝ]A := forward R
  let Q : E×A→L[ℝ]E×A := (ContinuousLinearMap.fst ℝ E A).prod (S.comp (ContinuousLinearMap.snd ℝ E A))
  let J : E×A→L[ℝ]Tape E n := (packCLM n).comp Q
  let N : Tape E n→L[ℝ]A := (ContinuousLinearMap.snd ℝ E A).comp (splitCLM n)
  have hS : ‖S‖≤1 := forward_norm_le R hR
  have hQ : ‖Q‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    change ‖(z.1,S z.2)‖≤‖(z.1,z.2)‖
    simp only [Prod.norm_def]
    exact max_le_max le_rfl ((S.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hS (norm_nonneg _)).trans_eq (one_mul _)))
  have hJ : ‖J‖≤1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (packCLM_norm_le n) hQ (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hSnd : ‖ContinuousLinearMap.snd ℝ E A‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact norm_snd_le z
  have hN : ‖N‖≤1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hSnd (splitCLM_norm_le n) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hEq : (fun z : E×A=>observedArray P z-z.2) = N ∘ mixedDisp R P ∘ J := by
    funext z
    change unpack (chart P (pack z.1 z.2))-z.2=
      N (mixedDisp R P (packCLM n (z.1,S z.2)))
    rw [packCLM_apply,pack_forward,mixed_exact,displacement,map_sub]
    have hNapply (w : Tape E n) : N w=unpack w := split_second n w
    rw [hNapply,hNapply,unpack_pack]
  have hJL : LipschitzWith 1 J := J.lipschitzWith.weaken (NNReal.coe_le_coe.mp hJ)
  have hNL : LipschitzWith 1 N := N.lipschitzWith.weaken (NNReal.coe_le_coe.mp hN)
  rw [hEq]
  simpa only [one_mul,mul_one] using hNL.comp (h.comp hJL)

#print axioms native_lip
end
end ColdStartV13.VisitStackNativeDisplacementCap
