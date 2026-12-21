import ColdStartV13.LocalZeroGainCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Regularity of the inverse of the original triangular local block. -/
namespace ColdStartV13.LocalZeroGainInverse
open Filter
open ColdStartV13.ComparisonTableTree ColdStartV13.LocalZeroGainBlock
open ColdStartV13.LocalZeroGainCoordinates
open scoped ContDiff NNReal

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ} {q L r : ℝ}

theorem fibreInverse_contDiff (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (u : ℝ) {k : NNReal}
    (hLip : LipschitzWith k (correction F hr hr1 u)) (hk : k<1)
    {n : ℕ∞ω} (hF : ∀ t : ℝ, 0<t → t≤1 → ContDiff ℝ n (F.force t))
    (hn : n≠0) (x : E) :
    ContDiff ℝ n ((fibreHomeomorph F hr hr1 u hLip hk x).symm : (E×E)→(E×E)) := by
  let C := fun z : E×E => correction F hr hr1 u (x,z)
  let T := fibreHomeomorph F hr hr1 u hLip hk x
  have hC : ContDiff ℝ n C := (correction_contDiff F hr hr1 u hF hn).comp
    (contDiff_const.prodMk contDiff_id)
  have hL : LipschitzWith k C := by
    change LipschitzWith k (correction F hr hr1 u ∘ fun z : E×E => (x,z))
    simpa using hLip.comp ((LipschitzWith.const x).prodMk LipschitzWith.id)
  have hT : ContDiff ℝ n (T : (E×E)→(E×E)) := contDiff_id.sub hC
  apply contDiff_iff_contDiffAt.mpr
  intro y
  let z := T.symm y
  let D := fderiv ℝ C z
  have hdc := (hC.differentiable hn z).hasFDerivAt
  have hN : ‖D‖ < 1 := (hdc.le_of_lipschitz hL).trans_lt
    (show (k:ℝ)<1 by exact_mod_cast hk)
  have huD : IsUnit (1-D) := isUnit_one_sub_of_norm_lt_one (x:=D) hN
  let e : (E×E) ≃L[ℝ] (E×E) := ContinuousLinearEquiv.ofUnit huD.unit
  have he : (e : (E×E)→L[ℝ](E×E))=1-D := huD.unit_spec
  have hd : HasFDerivAt T (e : (E×E)→L[ℝ](E×E)) z := by
    rw [he]
    exact (hasFDerivAt_id z).sub hdc
  have hTc : ContDiffAt ℝ n (T : (E×E)→(E×E)) z := hT.contDiffAt
  have hu := (hTc.hasStrictFDerivAt' hd hn).localInverse_unique (g := T.symm)
    (Eventually.of_forall T.symm_apply_apply)
  have hInv := (hTc.to_localInverse hd hn).congr_of_eventuallyEq hu
  exact T.apply_symm_apply y ▸ hInv

end
end ColdStartV13.LocalZeroGainInverse
