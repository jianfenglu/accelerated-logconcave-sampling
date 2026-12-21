import ColdStartV13.VisitGaussianV0704Step41ExecutedFormalL2
import ColdStartV13.VisitGaussianV0704Step37NativeReturnRecurrence

open private ColdStartV13.VisitGaussianV0704Step41ExecutedFormalL2.mem_shift
  from ColdStartV13.VisitGaussianV0704Step41ExecutedFormalL2
open private ColdStartV13.VisitGaussianV0704Step37NativeReturnRecurrence.exec_physical
  from ColdStartV13.VisitGaussianV0704Step37NativeReturnRecurrence
namespace ColdStartV13.VisitGaussianV0704Step42ExecutedMoments
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianV0704Step13NativeError ColdStartV13.VisitGaussianV0704Step41ExecutedFormalL2
open MeasureTheory WithLp
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "E" => ColdStartV13.VisitArrayConditioning.Space d

private def Children {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : Data d) (g : Vec d→Vec d) (n : Ω→Noise C.p d)
    (k : ℕ) (cfg : Config C.p d) (s : Ω→Config C.p d) : Prop :=
  match k with
  | 0 => True
  | k+1 => ∀ i,Family μ (outputCfg cfg (gridRows C.q C.L cfg 0 0) i)
      (fun w=>execOut C g (n w) k (s w) i)

set_option maxHeartbeats 430000 in
/-- Original executed return and next states have finite second
moment, directly by native affine arithmetic and the Lipschitz
gradient. No recursion-error bound is used for this finiteness,
so the weighted-max argument is not circular. -/
theorem finite {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Data d) (g : Vec d→Vec d) (n : Ω→Noise C.p d)
    {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (hN : ∀ p r,MemLp (fun w=>(toLp 2 (n w p r) : E)) 2 μ)
    (k : ℕ) {cfg : Config C.p d} {s : Ω→Config C.p d} (F : Family μ cfg s) :
    MemLp (fun w=>(toLp 2 (VisitController.visit C.q C.L g (n w) k (s w)).value : E)) 2 μ ∧
      Children μ C g n k cfg s := by
  classical
  induction k generalizing cfg s with
  | zero =>
    refine ⟨?_,trivial⟩
    have ht (w : Ω) : (s w).task=cfg.task := congrArg Layout.task (F.layout w)
    by_cases h : cfg.task=.decode
    · have e : (fun w=>(toLp 2 (VisitController.visit C.q C.L g (n w) 0 (s w)).value : E))=fun _=>0 := by
        funext w
        simp only [VisitController.visit,ht w,h,ite_true,WithLp.toLp_zero]
      rw [e]
      exact MemLp.zero'
    · let G := fun y : E=>(toLp 2 (g (ofLp y)) : E)
      let G₀ := fun y=>G y-G 0
      have hl : LipschitzWith (a+0) G₀ := hg.sub (LipschitzWith.const (G 0))
      have h₀ : G₀ 0=0 := sub_self _
      have H := (hl.comp_memLp h₀ F.center).add (memLp_const (G 0))
      have H' : MemLp (fun w=>G (toLp 2 (s w).row.center)) 2 μ := by
        have he : (fun w=>G (toLp 2 (s w).row.center))=
            (G₀ ∘ (fun w=>toLp 2 (s w).row.center))+(fun _=>G 0) := by
          funext w
          exact (sub_add_cancel (G (toLp 2 (s w).row.center)) (G 0)).symm
        rw [he]
        exact H
      simpa only [VisitController.visit,ht,ite_eq_right h,G,WithLp.ofLp_toLp] using H'
  | succ k ih =>
    have htask (w : Ω) : (s w).task=cfg.task := congrArg Layout.task (F.layout w)
    have hpath (w : Ω) : (s w).path=cfg.path := congrArg Layout.path (F.layout w)
    have hspeed (w : Ω) : (s w).row.speed=cfg.row.speed := congrArg (Label.δ ∘ Layout.row) (F.layout w)
    have hRef (a : Addr C.p×ℝ) (_ : a∈activeRefs cfg.row) :
        MemLp (fun w=>(toLp 2 (execRef C g (n w) k (s w) a.1).value : E)) 2 μ := by
      cases h : referCfg cfg a.1 with
      | none =>
        have H (w : Ω) : referCfg (s w) a.1=none := by
          have he := VisitGaussianOffTreeLayout.reference (F.layout w) a.1
          rw [h,Option.map_none] at he
          exact Option.map_eq_none_iff.mp he
        simpa only [execRef,H,Option.map_none,Option.getD_none,bad,WithLp.toLp_zero] using
          (MemLp.zero' : MemLp (fun _ : Ω=>(0:E)) 2 μ)
      | some cfg' =>
        obtain ⟨s',F',hS'⟩:=reference F a.1 h
        have e := (ih F').1
        simpa only [execRef,hS',Option.map_some,Option.getD_some] using e
    let S := fun w=>(toLp 2 (execShift C g (n w) k (s w)) : E)
    let G := fun w=>(toLp 2 (readGain (n w) (s w)) : E)
    have hS : MemLp S 2 μ := ColdStartV13.VisitGaussianV0704Step41ExecutedFormalL2.mem_shift C g n k F hN hRef
    have hG : MemLp G 2 μ := by
      let role : NoiseRole := if cfg.task=.physical then .physical
        else if cfg.task=.decode then .physical else .auxiliary
      simpa only [G,readGain,htask,hpath,role] using hN cfg.path role
    have child (i : Clock C.p) : Family μ (outputCfg cfg (gridRows C.q C.L cfg 0 0) i)
        (fun w=>execOut C g (n w) k (s w) i) := by
      simpa only [S,G,WithLp.ofLp_toLp,execOut] using output F C.q C.L S G hS hG i
    have hValue (i : Clock C.p) :
        MemLp (fun w=>(toLp 2 (VisitController.visit C.q C.L g (n w) k
          (execOut C g (n w) k (s w) i)).value : E)) 2 μ := (ih (child i)).1
    refine ⟨?_,child⟩
    let r := fun w=>(toLp 2 (VisitController.visit C.q C.L g (n w) (k+1) (s w)).value : E)
    let A := fun i w=>(toLp 2 (VisitController.visit C.q C.L g (n w) k
      (execOut C g (n w) k (s w) i)).value : E)
    change MemLp r 2 μ
    have hA : MemLp (fun w=>∑ i,outputWeight C.p i • A i w) 2 μ :=
      memLp_finsetSum _ (fun i _=>(hValue i).const_smul (outputWeight C.p i))
    cases h : cfg.task with
    | decode =>
      have e : r=A 0 := by
        funext w
        simp only [r,A,VisitController.visit,htask w,h,ite_true,execOut,execShift,execRef]
      rw [e]
      exact hValue 0
    | auxiliary =>
      have e : r=fun w=>(∑ i,outputWeight C.p i • A i w)-cfg.row.speed⁻¹ • G w := by
        funext w
        change (toLp 2 (VisitController.visit C.q C.L g (n w) (k+1) (s w)).value : E)=_
        rw [exec_aux C g (n w) k (s w) ((htask w).trans h),hspeed w]
      rw [e]
      change MemLp ((fun w=>∑ i,outputWeight C.p i • A i w)-cfg.row.speed⁻¹ • G) 2 μ
      exact hA.sub (hG.const_smul cfg.row.speed⁻¹)
    | physical =>
      have e : r=fun w=>∑ i,outputWeight C.p i • A i w :=
        funext (fun w=>ColdStartV13.VisitGaussianV0704Step37NativeReturnRecurrence.exec_physical C g (n w) k (s w) ((htask w).trans h))
      rw [e]
      exact hA

end
end ColdStartV13.VisitGaussianV0704Step42ExecutedMoments
#print axioms ColdStartV13.VisitGaussianV0704Step42ExecutedMoments.finite
