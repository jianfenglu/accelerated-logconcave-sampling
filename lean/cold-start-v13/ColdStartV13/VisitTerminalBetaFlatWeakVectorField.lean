import ColdStartV13.VisitTerminalBetaFlatWeakMark

namespace ColdStartV13.VisitTerminalBetaFlatWeakVectorField
open Real ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitTerminalComplementLift (vec lift)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (Tape)
open ColdStartV13.VisitTerminalBetaFlatWeakScore (source)
noncomputable section
variable {I J Y : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def pin (r : vec I) : vec J→L[ℝ]Y×vec (I×J) :=
  (0 : vec J→L[ℝ]Y).prod (lift r)

/-- Native Riesz vector for the original literal flattened row.
It uses the derivative of the same old positive Haar density, not a
separately defined conditional score. -/
def field (f : Y×vec (I×J)→ℝ) (x : Tape Y I J) (r : vec I) : vec J :=
  ((fderiv ℝ (log ∘ f) x.1).comp (pin r)).adjoint 1+(lift r).adjoint x.1.2

theorem inner_eq (f : Y×vec (I×J)→ℝ) (x : Tape Y I J) (r : vec I) (q : vec J) :
    inner ℝ q (field f x r)=source f x r q := by
  let D : vec J→L[ℝ]ℝ := (fderiv ℝ (log ∘ f) x.1).comp (pin r)
  change inner ℝ q (D.adjoint (1:ℝ)+(lift r).adjoint x.1.2)=_
  rw [inner_add_right,D.adjoint_inner_right q 1,Real.inner_apply,mul_one]
  rfl

/-- The vector whose conditional expectation is the actual diagonal
beta velocity. This exact identity is independent of the dimension of
the observed momentum and pays no coordinate-wise norm factor. -/
theorem signed (f : Y×vec (I×J)→ℝ) (x : Tape Y I J) (l e : vec I)
    (b : ℝ) (q : vec J) :
    inner ℝ q (field f x l-(b^2)⁻¹ • field f x (e-l))=
      source f x l q-(b^2)⁻¹*source f x (e-l) q := by
  rw [inner_sub_right,real_inner_smul_right,inner_eq,inner_eq]

theorem gradient_growth (f : Y×vec (I×J)→ℝ) (r : vec I) {K : ℝ} (hK : 0≤K)
    (hD : ∀x,‖fderiv ℝ (log ∘ f) x‖≤K*(1+‖x‖)) (x : Tape Y I J) :
    ‖field f x r‖≤(K*‖pin (Y:=Y) (J:=J) r‖+‖(lift (J:=J) r).adjoint‖)*(1+‖x‖) := by
  let L := (fderiv ℝ (log ∘ f) x.1).comp (pin (Y:=Y) (J:=J) r)
  let R := (lift (J:=J) r).adjoint
  have hX : ‖x.1‖≤‖x‖ := norm_fst_le x
  have hA : ‖x.1.2‖≤‖x‖ := (norm_snd_le x.1).trans hX
  have hL : ‖L‖≤K*(1+‖x‖)*‖pin (Y:=Y) (J:=J) r‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right
        ((hD x.1).trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hX) hK))
        (ContinuousLinearMap.opNorm_nonneg _))
  have hL' : ‖L.adjoint (1:ℝ)‖≤K*(1+‖x‖)*‖pin (Y:=Y) (J:=J) r‖ := by
    refine (L.adjoint.le_opNorm 1).trans ?_
    rw [norm_one,mul_one]
    exact (le_of_eq (ContinuousLinearMap.adjoint.norm_map L)).trans hL
  have hR : ‖R x.1.2‖≤‖R‖*(1+‖x‖) :=
    (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hA.trans (le_add_of_nonneg_left zero_le_one)) R.opNorm_nonneg)
  calc
    ‖field f x r‖≤‖L.adjoint (1:ℝ)‖+‖R x.1.2‖ := norm_add_le _ _
    _≤K*(1+‖x‖)*‖pin (Y:=Y) (J:=J) r‖+‖R‖*(1+‖x‖) := add_le_add hL' hR
    _=_ := by ring

end
end ColdStartV13.VisitTerminalBetaFlatWeakVectorField
#print axioms ColdStartV13.VisitTerminalBetaFlatWeakVectorField.inner_eq
#print axioms ColdStartV13.VisitTerminalBetaFlatWeakVectorField.gradient_growth
