import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackActualRootLip
import ColdStartV13.VisitFreshLiteralThird
import ColdStartV13.VisitInitialLagMarkedEnergy
import ColdStartV13.ClockScheduledHstarPrice

/-! Global Lipschitz regularity of the two literal initial marks.
This is only a qualitative moment domain witness. -/
namespace ColdStartV13.V0808InitialHeldMarkLip
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitRootMomentumInverse (actual_initial_momentum_diffeomorphism_three_lip)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B Fout)
open ColdStartV13.VisitInitialLagMarkedEnergy (mark Field)
open ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ClockScheduledPathRenderer (initialWeight)
open ColdStartV13.VisitFreshLiteralThird (weights_convert)
open scoped NNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem initial (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    ∃ L : NNReal,LipschitzWith L (fun y : X×X=>B C.frame t y.1 y.2) := by
  have hA : 90≤C.A := by have := C.hA;omega
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨e,hEq,_,_,_,L,_,hL,_⟩ :=
    actual_initial_momentum_diffeomorphism_three_lip (depth:=0) hA C.k16 rfl C.cut
      C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv
  have hE : (fun y : X×X=>B C.frame t y.1 y.2)=(fun y=>e y.1 y.2) := by
    funext y
    rw [hEq]
    change y.2+∑ j,initialWeight C.p (2*t) j • C.frame.force (rootRadius C.p j)
      (C.frame.rootSolve y.1 y.2 j)=_
    simp only [weights_convert C.p C.p1,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]
    unfold ColdStartV13.ClockScheduledHstarPrice.Data.frame ColdStartV13.ClockScheduledHstarPrice.Data.p
    rfl
  exact ⟨L,hE.symm ▸ hL⟩

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (b : Bool) :
    ∃ L : NNReal,LipschitzWith L (fun y : X×X=>mark C.frame t y.1 y.2 (if b then Field.array else Field.position)) := by
  obtain ⟨K,hK⟩ := initial C ht
  have hx : LipschitzWith 1 (Prod.fst : X×X→X) :=
    (ColdStartV13.ComparisonMomentStep.projection_lipschitz X).1
  have hz : LipschitzWith 1 (Prod.snd : X×X→X) :=
    (ColdStartV13.ComparisonMomentStep.projection_lipschitz X).2
  have hr : 0<Real.sqrt (1-t^2) :=
    Real.sqrt_pos.mpr (by nlinarith [ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
  have hr₁ : Real.sqrt (1-t^2)≤1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg t])
  have hTC := lipschitzWith_smul (β:=X) t
  have hF : LipschitzWith (C.frame.lip*(1+‖t‖₊*K)) (fun y : X×X=>Fout C.frame t y.1 y.2) :=
    (C.frame.force_lip hr hr₁).comp (hx.add (hTC.comp hK))
  cases b with
  | false =>
      exact ⟨_,hF.sub ((C.frame.force_lip zero_lt_one le_rfl).comp hx)⟩
  | true =>
      exact ⟨_,(hK.sub hz).add (hTC.comp hF)⟩
end
end ColdStartV13.V0808InitialHeldMarkLip
#assert_standard_axioms ColdStartV13.V0808InitialHeldMarkLip.initial
#assert_standard_axioms ColdStartV13.V0808InitialHeldMarkLip.actual
#print axioms ColdStartV13.V0808InitialHeldMarkLip.actual
