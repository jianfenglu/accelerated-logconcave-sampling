import ColdStartV13.VisitEdropNativeImpulseMap
import ColdStartV13.VisitImpulseNativeExactLocalReads
import ColdStartV13.VisitTerminalRealizeInput
import ColdStartV13.InitialBlockJacobian

namespace ColdStartV13.V0903SelectedChart
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitTerminalFullArrayPack VisitTerminalAllLabels VisitTerminalAllNodeTape
open VisitNativeTraceRead VisitSparePhysical VisitEdropNativeImpulseMap
open ComparisonTableTree ComparisonPhysicalDraws VisitTerminalRealizeInput
open VisitContinuousReadoutGrowth VisitLocalActualRayEnvelope VisitTerminalAllVisitChart
open InitialBlockJacobian InitialBlockCoordinates
open VisitEdropActualNoiseColumn
noncomputable section
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => State d (M p h)

/-- The full chart specified by the original terminal checkpoints is unique
as a function: position and root are fixed by the root clock, both labelled
local rows by the physical tree, and the complement by native reinsertion. -/
theorem actual (F : Frame p q L X) (hp : 1≤p) (g₁ g₂ : ℝ)
    (C : S≃S) (E : B p h d≃B p h d) (hC : C=native E)
    (hrow : ∀x : S,let z:=draw g₁ g₂ (pack p h d x)
      (C x).1=rootReadout F g₁ g₂ 1 z ∧ (C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x) ∧
      ∀w : N p h,(peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x))=
        actualLocalReadout F g₁ g₂ w.val zeroGain z) :
    (C:S→S)=chartMap F g₁ g₂ := by
  classical
  funext x
  let i := slot (p:=p) (h:=h) none
  let J := lift (d:=d) (basis i)
  let a := draw g₁ g₂ (pack p h d x)
  let y := VisitImpulseNativeExactLocal.formula F g₁ g₂ x
  let Z := J.adjoint y.2
  let W := initialBlock F (y.1,Z)
  have hread (v : S) : J.adjoint v.2=peek i v := by
    ext k
    change (lift (d:=d) (basis i)).adjoint v.2 k=readBlock i v.2 k
    rw [basis_adjoint,readBlock_apply]
  have hroot := VisitImpulseNativeExactLocalReads.root F g₁ g₂ x
  have hraw : comparisonZ g₁ g₂ a=Z := by
    change _=J.adjoint y.2
    rw [hroot.2,hread]
    exact congrArg (fun z : B p h d=>z.1.2) (realized g₁ g₂ (pack p h d x))
  have h0 : a.1.1=y.1 := hroot.1.symm
  have hc : rootReadout F g₁ g₂ 1 a=y.1+(1/2:ℝ) • W := by
    have t := rootReadout_node F g₁ g₂ (lastRoot p) a
    rw [lastRoot_node] at t
    change rootReadout F g₁ g₂ 1 a=F.rootSolve a.1.1 (comparisonZ g₁ g₂ a) (lastRoot p) at t
    rw [initialBlock_exact_endpoint F hp,hraw,h0] at t
    exact t
  obtain ⟨hY,hB,hLocal⟩ := hrow x
  have hW : peek i (C x)=W := by
    apply smul_right_injective X (by norm_num : (1/2:ℝ)≠0)
    apply add_left_cancel (a:=x.1)
    exact hB.symm.trans ((hY.trans hc).trans (congrArg (·+(1/2:ℝ) • W) hroot.1))
  have hloc := VisitImpulseNativeExactLocalReads.pack_formula F g₁ g₂ x
  have hL (w : N p h) : (peek (slot (some (.inl w))) y,peek (slot (some (.inr w))) y)=
      actualLocalReadout F g₁ g₂ w.val zeroGain a := congrArg (fun v : B p h d=>v.2 w) hloc
  let u := chartMap F g₁ g₂ x
  have hr (k : Fin (M p h)) :
      peek k u=peek k y+(if k=i then W-Z else 0) := by
    change readBlock k (y.2+lift (basis i) (W-Z))=_
    rw [map_add,block_lift]; rfl
  have matchrow (k : Fin (M p h)) : peek k (C x)=peek k u := by
    rw [hr]
    by_cases hk : k=i
    · subst k; rw [ite_eq_left rfl,hW,←hread y]; change W=Z+(W-Z); abel
    · rw [ite_eq_right hk,add_zero]
      by_cases hTag : ∃j : Ix p h,slot j=k
      · obtain ⟨j,rfl⟩ := hTag
        rcases j with _|j
        · exact False.elim (hk rfl)
        · rcases j with w|w
          · exact congrArg Prod.fst ((hLocal w).trans (hL w).symm)
          · exact congrArg Prod.snd ((hLocal w).trans (hL w).symm)
      · have off (w : B p h d) := outside (d:=d) k (fun j hj=>hTag ⟨j,hj⟩) w
        rw [hC]
        change peek k (x+fill p h d _)=peek k (x+fill p h d _)
        rw [map_add,map_add,off,off]
  apply Prod.ext (hY.trans hc)
  ext z
  exact congrArg (fun w : X=>w z.2) (matchrow z.1)

end
end ColdStartV13.V0903SelectedChart
#print axioms ColdStartV13.V0903SelectedChart.actual
