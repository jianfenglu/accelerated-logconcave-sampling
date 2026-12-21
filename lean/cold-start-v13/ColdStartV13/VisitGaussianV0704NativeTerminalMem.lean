import ColdStartV13.VisitGaussianV0704NativeMomentCover
import ColdStartV13.VisitGaussianV0704Step37NativeReturnRecurrence

open private ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout
  from ColdStartV13.VisitGaussianV0704Step34CursorTrace
namespace ColdStartV13.VisitGaussianV0704NativeTerminalMem
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianOffTreeSolve
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse ColdStartV13.VisitGaussianV0704Step17FixedTrace
open ColdStartV13.VisitGaussianV0704Step20WeightedIndex ColdStartV13.VisitGaussianV0704NativeMomentCover
open ColdStartV13.VisitGaussianV0704Step37NativeReturnRecurrence
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply MeasureTheory WithLp
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

/-- Rank of one literal observed native index is already fixed by its
original path; no creator moment estimate is used. -/
theorem rank_actual (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (n : Noise C.p d) (X Z : E) (j : I C B) :
    (entryAt C B g n X Z j).1=((nominal C B).get j).1 := by
  have h₁:=rank_path (entryAt C B g n X Z j)
  have h₂:=rank_path ((nominal C B).get j)
  rw [at_label C B g n X Z j] at h₁
  omega

private theorem lipschitz_memLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {q : ℝ≥0} {f : E→E} (h : LipschitzWith q f)
    (X : Ω→E) (hX : MemLp X 2 μ) : MemLp (fun w=>f (X w)) 2 μ := by
  let F := fun x=>f x-f 0
  have hf := h.sub (LipschitzWith.const (f 0))
  have h0 : F 0=0 := sub_self _
  have hE : (fun w=>f (X w))=F ∘ X+(fun _=>f 0) := by
    funext w
    exact (sub_add_cancel (f (X w)) (f 0)).symm
  rw [hE]
  exact (hf.comp_memLp h0 hX).add (memLp_const (f 0))

/-- Genuine native terminal L² follows from the forward same-tape
moments alone. The backward error analysis and the distinct creator
stamp/weight proof are not used to establish mere integrability. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (g : Vec d→Vec d) {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) (hj : ((nominal C B).get j).1=0) :
    MemLp (fun w : Realization d=>difference C B g (CNoise C P t g₁ g₂ w)
      (entryAt C B g (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w) j)) 2 (baseMeasure d) := by
  let cert := noStamp C B g P t g₁ g₂
  obtain ⟨k,b,V,mV,_,hT,hV⟩:=indexed C B bank g hg X P t g₁ g₂ cert j
  let n := CNoise C P t g₁ g₂
  let Z := CRoot C P t g₁ g₂
  let w₀ : Realization d := fun _=>0
  have hV₀ : entryAt C B g (n w₀) X (Z w₀) j=⟨k,b,V.run w₀⟩ := hV w₀
  have hk := rank_actual C B g (n w₀) X (Z w₀) j
  rw [hV₀,hj] at hk
  change k=0 at hk
  subst k
  let Y := fun w=>(toLp 2 (V.run w).exec.row.center : E)
  let x := fun w=>center (V.run w).cmp
  let r := V.cfg.row.radius
  have hr (w : Realization d) : (V.run w).cmp.cfg.row.radius=r :=
    congrArg (Label.r ∘ Layout.row) ((V.run w).hLayout.symm.trans (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V w))
  have hr0 : 0<r := by rw [←hr w₀];exact radius_pos C (valid C (V.run w₀).hCmp)
  have hr1 : r≤1 := by rw [←hr w₀];exact (valid C (V.run w₀).hCmp).radius_hi
  have hA := lipschitz_memLp (baseMeasure d) hg Y mV.1.center
  have hB := lipschitz_memLp (baseMeasure d) (C.frame.force_lip hr0 hr1) x mV.2.center
  have e : (fun w : Realization d=>difference C B g (n w) (entryAt C B g (n w) X (Z w) j))=
      fun w=>(toLp 2 (g (ofLp (Y w))) : E)-C.frame.force r (x w) := by
    funext w
    have ht : (V.run w).exec.task=V.cfg.task := congrArg Layout.task (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V w)
    have hAct : (V.run w).exec.task≠.decode := fun h=>hT (ht.symm.trans h)
    have hw : entryAt C B g (n w) X (Z w) j=⟨0,b,V.run w⟩ := hV w
    rw [hw,VisitGaussianV0704Step37NativeReturnRecurrence.terminal C B g (n w) _ hAct,hr w]
  rw [e]
  exact hA.sub hB

end
end ColdStartV13.VisitGaussianV0704NativeTerminalMem
#print axioms ColdStartV13.VisitGaussianV0704NativeTerminalMem.actual
