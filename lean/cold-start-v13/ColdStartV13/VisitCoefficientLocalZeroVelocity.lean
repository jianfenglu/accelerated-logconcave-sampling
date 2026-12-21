import ColdStartV13.VisitCoefficientZeroSkewCurrent
import ColdStartV13.VisitCoefficientLocalPiolaChart
import ColdStartV13.VisitCoefficientLocalZeroResidual
import ColdStartV13.VisitFreshSignedEndpoint
namespace ColdStartV13.VisitCoefficientLocalZeroVelocity
open Set Finset MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientZeroSkewCurrent ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitCoefficientSkewColumns ColdStartV13.VisitCoefficientLocalZeroFibre
open ColdStartV13.VisitCoefficientLocalNativePrice ColdStartV13.VisitCoefficientLocalBarePoint
open ColdStartV13.VisitCoefficientBareOutputs ColdStartV13.VisitCoefficientLocalBareDirection
open ColdStartV13.VisitCoefficientJointFramePrice ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientLocalPiolaLift
open ColdStartV13.VisitFreshPhysicalTriple ColdStartV13.VisitCoefficientLocalPiolaChart
open ColdStartV13.VisitFreshFittedClock ColdStartV13.ClockActualFittedWeightedBanks
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.LocalResidualNodes ColdStartV13.VisitLocalAugmentedReadoutJets
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitCoefficientActualAngular
open ColdStartV13.ClockFittedAllSlots ColdStartV13.LocalZeroGainBlock
open ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.ClockScheduledPathRenderer
open scoped ContDiff ENNReal
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "Z" => V (Bool×Fin d)
local notation "P" => E×E
local notation "W" => V (Option Bool×Fin d)

def Δ (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H) (term b : Bool) (x : E) (z : P) :=
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
  let Φ := clock b term C.frame hr.1 hr.2 x
  let t := (u i a:ℝ)
  deriv (fun h=>Φ h z) t-fderiv ℝ (Φ t) z (velocity C x hr.1 hr.2 z)

theorem embed (r : ℝ) (x : E) (w : Z) :
    includeBlock none (r⁻¹ • x)+twoBlocks w=scaled r (x,cut w) := by
  change includeBlock none (r⁻¹ • x)+(includeBlock (some false) _+includeBlock (some true) _)=
    includeBlock none (r⁻¹ • x)+includeBlock (some false) _+includeBlock (some true) _
  abel

theorem Yjoin (r : ℝ) (x : E) (w : P) : Y0 r x w.1 w.2 = includeBlock none (r⁻¹ • x)+twoBlocks (join w) := by
  rw [embed,cut_join]
  change includeBlock none _+(includeBlock (some false) _+includeBlock (some true) _)=
    includeBlock none _+includeBlock (some false) _+includeBlock (some true) _
  abel

theorem Zjoin (w : P) : slots w.1 w.2 = twoBlocks (join w) := by
  change _=includeBlock (some false) (cut (join w)).1+includeBlock (some true) (cut (join w)).2
  rw [cut_join]
  rfl

theorem packed_read {p : ℕ} {q L r : ℝ} (F : ComparisonTableTree.Frame p q L E) (hr : 0<r) (hr1 : r≤1) (term : Bool) (t : ℝ)
    (x : E) (w : Z) (k : Option Bool×Fin d) :
    let T := fittedCorrection term F hr hr1 0 t
    θpack T (includeBlock none (r⁻¹ • x)) k w =
    k.1.elim ((r⁻¹ • x) k.2) (fun b=>clock b term F hr hr1 x t (cut w) k.2) := by
  intro T
  change (includeBlock none (r⁻¹ • x)+twoBlocks w+T (includeBlock none (r⁻¹ • x)+twoBlocks w):W) k=_
  rw [embed,scaled_clk]
  rcases k with ⟨_|b,k⟩
  · change (threeBlock (r⁻¹ • x,clk term F hr hr1 t (x,cut w))) (none,k)=_
    simp [threeBlock,includeBlock_apply]
  · cases b <;> simp [scaled,threeBlock,includeBlock_apply,clk,clock,coord]

theorem time_read {p : ℕ} {q L r : ℝ} (F : ComparisonTableTree.Frame p q L E) (hr : 0<r) (hr1 : r≤1) (term : Bool)
    (t : ℝ) (x : E) (w : P) (k : Option Bool×Fin d) :
    marksPack d (deriv (fun h=>localClock term F hr hr1 x h (WithLp.toLp 2 w)) t) k =
    k.1.elim 0 (fun b=>(deriv (fun h=>clock b term F hr hr1 x h w) t) k.2) := by
  let T := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  let z := WithLp.toLp 2 w
  have h₁ := actual_wClock_hasDerivAt term F hr hr1 x t z
  have h₂ := fittedG_hasDerivAt F hr hr1 t (x,w)
  have hp : deriv (fun h=>localClock term F hr hr1 x h (WithLp.toLp 2 w)) t=
      T.symm (deriv (fun h=>clock false term F hr hr1 x h w) t,deriv (fun h=>clock true term F hr hr1 x h w) t) :=
    (T.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (h₁.prodMk h₂)).deriv.trans
        (congrArg₂ (fun v w : E=>T.symm (v,w)) h₁.deriv.symm h₂.deriv.symm)
  rcases k with ⟨_|b,k⟩
  · exact (marksPack_coordinate _ _).1
  · cases b
    · rw [(marksPack_coordinate _ _).2.1,hp];rfl
    · rw [(marksPack_coordinate _ _).2.2,hp];rfl

theorem signed (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (term : Bool) (x : E) (w : P) (k : Option Bool×Fin d) :
    gaussianE C u i a term .vel x w.1 w.2 k=k.1.elim 0 (fun b=>Δ C u i a term b x w k.2) := by
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
  let r := radius C.q i.val (List.ofFn a.2)
  let t := u i a
  let V := velocity C x hr.1 hr.2
  let b : W := includeBlock none (r⁻¹ • x)
  let T := fittedCorrection term C.frame hr.1 hr.2 0 t
  let B := localP (d:=d) (nodeSlot C i a)
  let F := mtx C u i a term .vel
  have hp := packed_read C.frame hr.1 hr.2 term t x
  have hcut := current C u i a term x k (join w)
  change _=fderiv ℝ (θpack T b k) (join w) (join (V (cut (join w)))) at hcut
  rw [cut_join] at hcut
  change bareField C u i a term .vel x (marksCLM d (Y0 r x w.1 w.2)) k-VisitCoefficientZeroAdjoint.gauss F B k (Y0 r x w.1 w.2) (slots w.1 w.2)=_
  rw [VisitCoefficientLocalZeroResidual.refresh_marks]
  change marksPack d (deriv (fun h=>localClock term C.frame hr.1 hr.2 x h (WithLp.toLp 2 w)) t) k-
    VisitCoefficientZeroAdjoint.gauss F B k (Y0 r x w.1 w.2) (slots w.1 w.2)=_
  rw [time_read,Yjoin,Zjoin,hcut]
  rcases k with ⟨_|j,k⟩
  · have hh : θpack T b (none,k)=fun _=>((r⁻¹ • x) k) := funext (fun z=>hp z (none,k))
    rw [hh,fderiv_const_apply]
    simp
  · let Φ := clock j term C.frame hr.1 hr.2 x t
    let A : E→L[ℝ]ℝ := EuclideanSpace.proj k
    have hA : 90≤C.A := by have := C.hA;omega
    have hs := (VisitFreshFittedClock.rows hA C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc C.hlip C.x₀ C.hmode j term x t.property).1
    change ContDiff ℝ ω Φ at hs
    have hrow : θpack T b (some j,k)=A ∘ Φ ∘ cut := funext (fun z=>hp z (some j,k))
    have hd := (A.hasFDerivAt.comp (join w) (((hs.differentiable (by simp) _).hasFDerivAt.comp (join w) cut.hasFDerivAt))).fderiv
    rw [hrow,hd]
    simp only [ContinuousLinearMap.comp_apply,cut_join,Option.elim_some]
    rfl

theorem energy (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (term : Bool) (x : E) (w : P) :
    (∑k,(gaussianE C u i a term .vel x w.1 w.2 k)^2)=
      ‖Δ C u i a term false x w‖^2+‖Δ C u i a term true x w‖^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool]
  simp_rw [signed]
  simp [EuclideanSpace.real_norm_sq_eq,add_comm]

end
end ColdStartV13.VisitCoefficientLocalZeroVelocity
#print axioms ColdStartV13.VisitCoefficientLocalZeroVelocity.signed
#print axioms ColdStartV13.VisitCoefficientLocalZeroVelocity.energy


