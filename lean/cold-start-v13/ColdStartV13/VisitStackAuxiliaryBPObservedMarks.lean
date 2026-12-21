import ColdStartV13.VisitTerminalNativeUpperPhysical

namespace ColdStartV13.VisitStackAuxiliaryBPObservedMarks
open ContinuousLinearMap InnerProductSpace MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalActualUpperLaw (Block unpack)
open ColdStartV13.VisitTerminalUpperPhysicalMarks
open scoped RealInnerProductSpace Gradient BigOperators
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "Y" => X×(Fin n→X)
local notation "B" => Block d n

def posDir : X→L[ℝ]B := (inl ℝ Y X).comp (inl ℝ X (Fin n→X))
def arrayDir (η : Fin n→ℝ) : X→L[ℝ]B :=
  (inl ℝ Y X).comp ((inr ℝ X (Fin n→X)).comp (ContinuousLinearMap.pi (fun i=>η i • ContinuousLinearMap.id ℝ X)))
def bankRef (η : Fin n→ℝ) (w : B) : X→L[ℝ]ℝ := ∑i,η i • innerSL ℝ (w.1.2 i)
def spareRef (Q : B→ℝ) (w : B) : X→L[ℝ]ℝ :=
  (fderiv ℝ (Real.log ∘ Q) w).comp (inr ℝ Y X)+innerSL ℝ w.2
def U (Q : B→ℝ) (J : X→ℝ) (w : B) : X :=
  (toDual ℝ X).symm ((fderiv ℝ (Real.log ∘ Q) w).comp posDir)+gradient J w.1.1
def F0 (Q : B→ℝ) (η : Fin n→ℝ) (r : ℝ) (w : B) : X :=
  (toDual ℝ X).symm ((fderiv ℝ (Real.log ∘ Q) w).comp (arrayDir η)+bankRef η w-
    ((∑j,(η j)^2)*r⁻¹) • spareRef Q w)

theorem pos_test (Q : B→ℝ) (J : X→ℝ) (w : B) (q : X) :
    inner ℝ (U Q J w) q=pos Q (fun y=>fderiv ℝ J y q) q w := by
  rw [U,inner_add_left,toDual_symm_apply,show inner ℝ (gradient J w.1.1) q=
    fderiv ℝ J w.1.1 q from toDual_symm_apply]
  rfl

theorem trans_test (Q : B→ℝ) (η : Fin n→ℝ) (r : ℝ) (w : B) (q : X) :
    inner ℝ (F0 Q η r w) q=VisitTerminalUpperPhysicalMarks.residual Q η r q w := by
  rw [F0,toDual_symm_apply]
  unfold VisitTerminalUpperPhysicalMarks.residual VisitTerminalUpperPhysicalMarks.bank
    VisitTerminalUpperPhysicalMarks.z bankRef spareRef arrayDir
  have hpi : (ContinuousLinearMap.pi (fun i => η i • ContinuousLinearMap.id ℝ X)) q =
      (fun i => η i • q) := by
    funext i
    rfl
  simp only [_root_.add_apply,_root_.sub_apply,_root_.sum_apply,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,
    hpi,innerSL_apply_apply,smul_eq_mul]
  ring

theorem U_continuous (Q : B→ℝ) (hQ : ContDiff ℝ 2 Q) (pQ : ∀x,0<Q x)
    (J : X→ℝ) (hJ : ContDiff ℝ 2 J) : Continuous (U Q J) := by
  unfold U
  let D := fderiv ℝ (Real.log ∘ Q)
  have hD : Continuous D := (hQ.log (fun x=>(pQ x).ne')).continuous_fderiv (by norm_num)
  have h₀ : Continuous (fun w : B=> (toDual ℝ X).symm ((D w).comp posDir)) :=
    (toDual ℝ X).symm.continuous.comp
      ((((ContinuousLinearMap.compL ℝ X B ℝ).flip posDir).continuous).comp hD)
  have h₁ : Continuous (gradient J) := (toDual ℝ X).symm.continuous.comp (hJ.continuous_fderiv (by norm_num))
  exact h₀.add (h₁.comp (continuous_fst.comp continuous_fst))

theorem F0_continuous (Q : B→ℝ) (hQ : ContDiff ℝ 2 Q) (pQ : ∀x,0<Q x)
    (η : Fin n→ℝ) (r : ℝ) : Continuous (F0 Q η r) := by
  unfold F0
  let D := fderiv ℝ (Real.log ∘ Q)
  have hD : Continuous D := (hQ.log (fun x=>(pQ x).ne')).continuous_fderiv (by norm_num)
  have pre (P : X→L[ℝ]B) : Continuous (fun w : B=>(D w).comp P) :=
    (((ContinuousLinearMap.compL ℝ X B ℝ).flip P).continuous).comp hD
  have C₁ : Continuous (bankRef (d:=d) η) := by
    unfold bankRef
    apply continuous_finsetSum
    intro i _
    have hi : Continuous (fun w : B => (innerSL ℝ) (w.1.2 i)) :=
      (innerSL ℝ).continuous.comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
    change Continuous ((fun _ : B => η i) • (fun w : B => (innerSL ℝ) (w.1.2 i)))
    exact (continuous_const : Continuous (fun _ : B => η i)).smul hi
  have C₂ : Continuous (spareRef Q) := by
    unfold spareRef
    exact (pre _).add ((innerSL ℝ).continuous.comp continuous_snd)
  let κ : ℝ := (∑ j, (η j)^2)*r⁻¹
  have C₃ : Continuous (fun w : B => κ • spareRef Q w) := by
    change Continuous ((fun _ : B => κ) • spareRef Q)
    exact (continuous_const : Continuous (fun _ : B => κ)).smul C₂
  exact (toDual ℝ X).symm.continuous.comp (((pre _).add C₁).sub C₃)

end
end ColdStartV13.VisitStackAuxiliaryBPObservedMarks
#print axioms ColdStartV13.VisitStackAuxiliaryBPObservedMarks.pos_test
#print axioms ColdStartV13.VisitStackAuxiliaryBPObservedMarks.trans_test
#print axioms ColdStartV13.VisitStackAuxiliaryBPObservedMarks.U_continuous
#print axioms ColdStartV13.VisitStackAuxiliaryBPObservedMarks.F0_continuous
