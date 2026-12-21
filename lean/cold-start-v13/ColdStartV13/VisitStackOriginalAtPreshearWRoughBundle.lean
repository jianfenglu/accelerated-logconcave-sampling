import ColdStartV13.VisitStackWholeTreeScaledInverse
import ColdStartV13.VisitNativeChronologicalBridge
import ColdStartV13.VisitStackOriginalAtPreshearFirst

namespace ColdStartV13.VisitStackWholeTreeWRough
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitStackWholeTreeScaledInverse (diagonal_norm)
open ColdStartV13.VisitNativeChronologicalBridge (dArray dArray_slice)
open scoped BigOperators
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m

/-- The crude pointwise W bound follows from the genuine first stack
estimate alone. This does not replace the sharper same-Hstar Ω test;
it is for the original finite-precision tail on the same fields. -/
theorem actual (C : S≃S) (hC : Differentiable ℝ C)
    (r : Fin m→ℝ) (hr : ∀k,r k≠0) (hR : ∀k,|r k|≤1)
    {B : ℝ} (hB : 0≤B) :
    let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) r hr)
    (∀w : S,‖fderiv ℝ (fun u : S=>(C (L.symm u)).2-(L.symm u).2) w‖≤B) →
    ∀ (y : S) (v : A),‖dArray C y v-v‖≤B*‖v‖ := by
  intro L hF y v
  let I := ContinuousLinearMap.inr ℝ X A
  let f : S→A := fun w=>(C (L.symm w)).2-(L.symm w).2
  let g : A→S := fun a=>L (y.1,a)
  have hf : Differentiable ℝ f := ((hC.comp L.symm.differentiable).snd).sub L.symm.differentiable.snd
  have hG : HasFDerivAt g (L.toContinuousLinearMap.comp I) y.2 :=
    L.hasFDerivAt.comp y.2 (hasFDerivAt_prodMk_right y.1 y.2)
  have hRaw : HasFDerivAt (fun a : A=>(C (y.1,a)).2-a)
      ((dArray C y)-ContinuousLinearMap.id ℝ A) y.2 := by
    have hD : HasFDerivAt (fun a : A=>(C (y.1,a)).2) (dArray C y) y.2 := by
      have hs : DifferentiableAt ℝ (fun a : A=>(C (y.1,a)).2) y.2 :=
        (((hC y).hasFDerivAt.comp y.2 (hasFDerivAt_prodMk_right y.1 y.2)).snd).differentiableAt
      rw [dArray_slice C hC y]
      exact hs.hasFDerivAt
    exact hD.sub (hasFDerivAt_id y.2)
  have hg : g y.2=L y := rfl
  have hEq : f ∘ g = (fun a : A=>(C (y.1,a)).2-a) := by
    funext a
    change (C (L.symm (L (y.1,a)))).2-(L.symm (L (y.1,a))).2=_
    rw [L.symm_apply_apply]
  have hD := ((hf (g y.2)).hasFDerivAt.comp y.2 hG).fderiv
  have hE : (dArray C y)-ContinuousLinearMap.id ℝ A =
      (fderiv ℝ f (L y)).comp (L.toContinuousLinearMap.comp I) := by
    calc
      _=fderiv ℝ (fun a : A=>(C (y.1,a)).2-a) y.2 := hRaw.fderiv.symm
      _=fderiv ℝ (f ∘ g) y.2 := congrArg (fun F : A→A=>fderiv ℝ F y.2) hEq.symm
      _=_ := by rw [hD,hg]
  have he : dArray C y v-v = fderiv ℝ f (L y) ((0:X),scale r hr v) := by
    have h := DFunLike.congr_fun hE v
    exact h
  have hv : ‖((0:X),scale r hr v)‖≤‖v‖ := by
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact ((scale r hr).toContinuousLinearMap.le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg _) (diagonal_norm r hr hR))
  rw [he]
  refine ((fderiv ℝ f (L y)).le_opNorm _).trans ?_
  exact mul_le_mul (hF (L y)) hv (norm_nonneg _) hB

/-- Literal norm-squared price for a manuscript column of norm at
most two, on the very same native array as the original W. -/
theorem lifted (C : S≃S) (hC : Differentiable ℝ C)
    (r : Fin m→ℝ) (hr : ∀k,r k≠0) (hR : ∀k,|r k|≤1)
    {B : ℝ} (hB : 0≤B) :
    let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) r hr)
    (∀w : S,‖fderiv ℝ (fun u : S=>(C (L.symm u)).2-(L.symm u).2) w‖≤B) →
    ∀ (y : S) (b : Fin m→ℝ) (_hb : ∑j,(b j)^2≤4) (z : X),
      ‖dArray C y (lift b z)-lift b z‖^2≤4*B^2*‖z‖^2 := by
  intro L hF y b hb z
  have hlift : ‖lift b z‖^2=(∑j,(b j)^2)*‖z‖^2 := by
    simp only [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,lift_apply,mul_pow,←Finset.mul_sum,Finset.sum_mul]
  have h := pow_le_pow_left₀ (norm_nonneg _) (actual C hC r hr hR hB hF y (lift b z)) 2
  rw [mul_pow,hlift] at h
  refine h.trans ?_
  calc
    _≤B^2*(4*‖z‖^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) (sq_nonneg _)
    _=_ := by ring

end
end ColdStartV13.VisitStackWholeTreeWRough
#print axioms ColdStartV13.VisitStackWholeTreeWRough.actual
#print axioms ColdStartV13.VisitStackWholeTreeWRough.lifted

namespace ColdStartV13.VisitStackOriginalAtPreshearWRough
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitTerminalAllNodeTape (B)
open ColdStartV13.VisitTerminalFullArrayPack (native pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitNativeChronologicalBridge (dArray)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout)
open ColdStartV13.VisitStackWholeTreePhysicalRadius (physicalRadius bounds)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open scoped BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- The exact same-selected original E₀ now supplies the literal
whole-chart W crude operator. Use this only for finite-p tails; the
sharp Ω charge still tests the original same-law H_* geometry. -/
theorem actual (D : Data d) (g₁ g₂ : ℝ) :
    let h := D.H-1
    let S := State d (M D.p h)
    ∀ (C : S≃S) (E₀ : B D.p h d≃B D.p h d)
      (_hChart : C=native (E₀.trans (shearPack (1/2))))
      (_hDiff : Differentiable ℝ (native E₀)),
    (∀x : S,(C x).1=rootReadout D.frame g₁ g₂ 1 (draw g₁ g₂ (pack D.p h d x))) →
    (∀x : S,(C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x)) →
    (∀x : S,∀w : N D.p h,
      (peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x))=
        actualLocalReadout D.frame g₁ g₂ w.val zeroGain (draw g₁ g₂ (pack D.p h d x))) →
    ∀ (y : S) (v : ArraySpace (M D.p h) d),
      ‖dArray (native E₀) y v-v‖≤(528482304*D.q⁻¹^12*D.a)*‖v‖ := by
  intro h S C E₀ hChart hDiff hY hZ hRows
  let r := physicalRadius D.q (p:=D.p) (h:=h)
  let hr : ∀j,r j≠0 := fun j=>(bounds D.frame j).1.ne'
  have hR (j : Fin (M D.p h)) : |r j|≤1 := by
    rw [abs_of_pos (bounds D.frame j).1]
    exact (bounds D.frame j).2
  have ha : 0<D.a := D.pars.1
  have hB : 0≤528482304*D.q⁻¹^12*D.a :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr D.frame.q_pos.le) _)) ha.le
  have hFirst := VisitStackOriginalAtPreshearFirst.actual D g₁ g₂ C E₀ hChart hY hZ hRows
  exact VisitStackWholeTreeWRough.actual (native E₀) hDiff r hr hR hB hFirst.2.1

end
end ColdStartV13.VisitStackOriginalAtPreshearWRough
#print axioms ColdStartV13.VisitStackOriginalAtPreshearWRough.actual
