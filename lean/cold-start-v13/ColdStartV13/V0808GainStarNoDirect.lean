import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarPreshearPayoff
import ColdStartV13.V0808GainEndpointStarMaterial
import ColdStartV13.V0808GainNativeTangents

/-! On the full-tree uniform gain path the native root clock is fixed.
The promoted root in the actual full-tree map reads only X and its
original Z; the native gain tangent changes neither. The pure translated
reference Hessian therefore contributes exactly zero to the signed lift. -/
namespace ColdStartV13.V0808GainStarNoDirect
open Filter ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.ComparisonPhysicalDraws (readBlock readBlock_apply comparisonZ)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitTerminalAllNodeTape (B source)
open ColdStartV13.VisitTerminalFullArrayPack (native pack right_inv)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.VisitTraceExtension (read_replace)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitCoefficientPhysicalPath (tangent)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select_root)
open ColdStartV13.V0808UniformGainColumn (uniformRetained uniformDirection)
open ColdStartV13.V0808GainNativeTangents (compactPath db)
open ColdStartV13.V0808GainEndpointStarMaterial (StarMaterial)
open ColdStartV13.V0808GainStarPreshearPayoff (starCoeff)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (full)
open ColdStartV13.VisitGainNativeSpare (momentum)
open ColdStartV13.VisitChartDivergence (push)
noncomputable section

variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "root" C:max => slot (p:=Data.p C) (h:=h) none

theorem tangent_root (C : Data d) (ζ : Reduction C.p (h+1)) (s p θ : ℝ) :
    db p (tangent (precisionGain p) (uniformRetained ζ s θ)
        (uniformDirection ζ s)) (root C)=0 := by
  unfold db
  rw [select_root]
  let j : Fin (ClockScheduledRetainedColumn.Total C.p (h+1)) := 0
  have hj : (0 : Fin (ClockScheduledRetainedColumn.Total C.p (h+1)+1))=j.castSucc :=
    Fin.ext rfl
  rw [hj,tangent,Fin.lastCases_castSucc]
  change (0:ℝ)/precisionGain p=0
  exact zero_div _

theorem root_read (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hm : StarMaterial C H E c) (q : S C) :
    peek (root C) (E q)=initialMomentumAt C.frame C.p1 ((1,q.1),peek (root C) q) := by
  obtain ⟨E₀,rfl,_,_,_,hRows⟩ := hm
  let Q := pack C.p h d q
  let z := draw 0 0 Q
  have hs : source 0 0 z=Q := realized 0 0 Q
  have hx : z.1.1=q.1 := rfl
  have hr : comparisonZ 0 0 z=peek (root C) q := congrArg (fun y : B C.p h d=>y.1.2) hs
  have h := congrArg (fun y : B C.p h d=>y.1.2)
    (read_replace _ _ (right_inv C.p h d) E₀ q)
  change peek (root C) (native E₀ q)=(E₀ Q).1.2 at h
  have he : (E₀ (source 0 0 z)).1.2 =
      initialMomentumAt C.frame C.p1 ((1,z.1.1),comparisonZ 0 0 z) :=
    (hRows 0 0 z).2.1
  rw [hs,hx,hr] at he
  exact h.trans he

/-- The true pushed compact velocity has zero translated-center read.
This is the exact pure Hessian direction in the reference cancellation,
with its compensated spare still included in the native tangent. -/
theorem actual (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hm : StarMaterial C H E c) (hE : Differentiable ℝ E)
    (ζ : Reduction C.p (h+1)) (s p θ : ℝ) (k : Joint X→ℝ) (y : S C) :
    let b := compactPath p (uniformRetained ζ s) θ
    let t := db p (tangent (precisionGain p) (uniformRetained ζ s θ) (uniformDirection ζ s))
    (lift (d:=d) c).adjoint (push E (full k b t) y).2=0 := by
  intro b t
  let x := E.symm y
  let u : S C := (0,lift t (momentum k b x))
  have hu : peek (root C) u=0 := by
    ext i
    change readBlock (root C) (lift t (momentum k b x)) i=0
    rw [readBlock_apply,lift_apply,show t (root C)=0 from tangent_root C ζ s p θ,zero_mul]
  let g : S C→X := fun q=>peek (root C) (E q)
  let L := (peek (root C)).comp (fderiv ℝ E x)
  have hg : HasFDerivAt g L (x+(0:ℝ) • u) := by
    have hg₀ : HasFDerivAt g L x :=
      (peek (root C)).hasFDerivAt.comp x (hE x).hasFDerivAt
    simpa only [zero_smul,add_zero] using hg₀
  have hLine : HasDerivAt (fun r : ℝ=>x+r • u) u 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  have hFixed (r : ℝ) : g (x+r • u)=g x := by
    dsimp only [g]
    rw [root_read C H E c hm,root_read C H E c hm]
    have hx : (x+r • u).1=x.1 := by
      change x.1+r • (0:X)=x.1
      rw [smul_zero,add_zero]
    rw [hx,map_add,map_smul,hu,smul_zero,add_zero]
  have hComposed : HasDerivAt (fun r : ℝ=>g (x+r • u)) (L u) 0 :=
    HasFDerivAt.comp_hasDerivAt (l:=g) (f:=fun r : ℝ=>x+r • u) 0 hg hLine
  have hConstant : HasDerivAt (fun r : ℝ=>g (x+r • u)) 0 0 :=
    (hasDerivAt_const (0:ℝ) (g x)).congr_of_eventuallyEq (Eventually.of_forall hFixed)
  have hD : L u=0 := hComposed.unique hConstant
  have hc : c=starCoeff C.p h := by
    obtain ⟨_,_,hv,_,_,_⟩ := hm
    exact hv
  change (lift c).adjoint ((fderiv ℝ E x) u).2=0
  rw [hc,V0808GainStarPreshearPayoff.adjoint]
  change (1/2:ℝ) • L u=0
  rw [hD,smul_zero]

end
end ColdStartV13.V0808GainStarNoDirect
#assert_standard_axioms ColdStartV13.V0808GainStarNoDirect.tangent_root
#assert_standard_axioms ColdStartV13.V0808GainStarNoDirect.root_read
#assert_standard_axioms ColdStartV13.V0808GainStarNoDirect.actual
#print axioms ColdStartV13.V0808GainStarNoDirect.actual
