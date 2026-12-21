import ColdStartV13.VisitAmbientGainPDE
import ColdStartV13.VisitStackPriceCalculus
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903TimeNativeVelocity
open Real MeasureTheory WithLp ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (mid full)
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.VisitChartDivergence (push)
open ColdStartV13.VisitStackPriceCalculus (Priced)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace n d
local notation "S" => State d n

/-- True pushed velocity of the original unit-coefficient source is C¹
and grows at most linearly; no assumption about growth of its Jacobian or
higher jets of the old likelihood. -/
theorem actual (C : S≃S) (hC : ContDiff ℝ 2 C) (hi : ContDiff ℝ 2 C.symm)
    (pc : Priced C) (pi : Priced C.symm) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hp : ∀x,0<k x)
    {K : ℝ} (hK : 0≤K) (grad : ∀x,‖fderiv ℝ (log ∘ k) x‖≤K*(1+‖x‖)) (c v : Fin n→ℝ) :
    let V := push C (full k c v)
    ContDiff ℝ 1 V ∧ ∃ M≥0,∀z,‖V z‖≤M*(1+‖z‖) := by
  intro V
  let J := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap
  let P := J.comp (inr ℝ X X)
  let R := (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Q := (inr ℝ X Y).comp (lift (d:=d) v)
  let L := Q.comp (R.comp ((compL ℝ X (Joint X) ℝ).flip P))
  let A := readL (d:=d) c
  let g := log ∘ k
  have dg : ContDiff ℝ 2 g := hk.log (fun x=>(hp x).ne')
  have eq : full k c v=L ∘ (fderiv ℝ g) ∘ A := by
    funext z
    have hP : HasFDerivAt (fun y:X=>WithLp.toLp 2 (z.1,y)) P ((lift (d:=d) c).adjoint z.2) :=
      J.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right _ _)
    have hq := ((dg.differentiable (by norm_num) _).hasFDerivAt.comp _ hP).fderiv
    change fderiv ℝ (fun y=>mid k (z.1,y)) ((lift c).adjoint z.2)=(fderiv ℝ g (A z)).comp P at hq
    change (0,(lift v) ((toDual ℝ X).symm (fderiv ℝ (fun y=>mid k (z.1,y)) ((lift c).adjoint z.2))))=_
    rw [hq];rfl
  have cu : ContDiff ℝ 1 (full k c v) := eq ▸ L.contDiff.comp ((dg.fderiv_right (m:=1) (by norm_num)).comp A.contDiff)
  have ci : ContDiff ℝ 1 C.symm := hi.of_le (by norm_num)
  refine ⟨((hC.fderiv_right (m:=1) (by norm_num)).comp ci).clm_apply (cu.comp ci),?_⟩
  obtain ⟨F,_,hF⟩ := pc
  obtain ⟨I,_,hI⟩ := pi
  let B := 1+(I:ℝ)+‖C.symm 0‖
  have b0 : 0≤B := by dsimp [B]; positivity
  let K' := (F:ℝ)*‖L‖*K*(1+‖A‖*B)
  refine ⟨K',by dsimp [K']; positivity,?_⟩
  intro z
  have y : ‖C.symm z‖≤B*(1+‖z‖) := by
    have hy := hI.lip.norm_sub_le z 0
    rw [sub_zero] at hy
    have hy' := norm_le_norm_sub_add (C.symm z) (C.symm 0)
    dsimp only [B]
    nlinarith [I.coe_nonneg,norm_nonneg (C.symm 0),norm_nonneg z,mul_nonneg (norm_nonneg (C.symm 0)) (norm_nonneg z)]
  have q₀ : 1+‖A (C.symm z)‖≤(1+‖A‖*B)*(1+‖z‖) := by
    have hr := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left y (norm_nonneg _))
    nlinarith [norm_nonneg z]
  change ‖fderiv ℝ C (C.symm z) (full k c v (C.symm z))‖≤_
  rw [eq]
  calc
    _ ≤ (F:ℝ)*‖L (fderiv ℝ g (A (C.symm z)))‖ := ((fderiv ℝ C (C.symm z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hF.diff _).hasFDerivAt.le_of_lipschitz hF.lip) (norm_nonneg _))
    _ ≤ (F:ℝ)*(‖L‖*(K*((1+‖A‖*B)*(1+‖z‖)))) := mul_le_mul_of_nonneg_left
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((grad _).trans
        (mul_le_mul_of_nonneg_left q₀ hK)) (norm_nonneg _))) F.coe_nonneg
    _ = _ := by dsimp only [K'];ring

end
end ColdStartV13.V0903TimeNativeVelocity
#assert_standard_axioms ColdStartV13.V0903TimeNativeVelocity.actual
