import ColdStartV13.VisitGaussianOffTreeHistoryState
import ColdStartV13.VisitGaussianV0704Step13NativeError
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open private ColdStartV13.VisitGaussianV0704Step13NativeError.accumulate_sum
  ColdStartV13.VisitGaussianV0704Step13NativeError.toLp_list_sum
  from ColdStartV13.VisitGaussianV0704Step13NativeError
namespace ColdStartV13.VisitGaussianV0704Step41ExecutedFormalL2
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeHistoryState (loadCenter)
open ColdStartV13.VisitGaussianV0704Step13NativeError
open MeasureTheory Finset WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => ColdStartV13.VisitArrayConditioning.Space d

/-- Qualitative L² of formal executed centers, including every row
already saved in the current original scope. It assumes no size
bound, no clock matching and no independence. -/
structure Family {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p : ℕ}
    (cfg : Config p d) (s : Ω→Config p d) : Prop where
  layout : ∀ w,layout (s w)=layout cfg
  center : MemLp (fun w=>(toLp 2 (s w).row.center : E)) 2 μ
  stored : ∀ a,MemLp (fun w=>loadCenter (s w) a) 2 μ

private theorem ref_fields {p : ℕ} {s r : Config p d} {a : Addr p}
    (h : referCfg s a=some r) :
    r.scope=s.scope ∧ toLp 2 r.row.center=loadCenter s a := by
  unfold referCfg at h
  cases hA : s.scope.getRow a with
  | none => simp only [hA,Option.map_none,reduceCtorEq] at h
  | some q =>
    have e:=Option.some.inj (by simpa only [hA,Option.map_some] using h)
    cases e
    exact ⟨rfl,by simp only [loadCenter,hA,Option.elim_some]⟩

theorem reference {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}
    {cfg cfg' : Config p d} {s : Ω→Config p d} (F : Family μ cfg s)
    (a : Addr p) (h : referCfg cfg a=some cfg') :
    ∃ s' : Ω→Config p d,Family μ cfg' s' ∧ ∀ w,referCfg (s w) a=some (s' w) := by
  classical
  have hE w := VisitGaussianOffTreeLayout.reference (F.layout w) a
  have exist w : ∃ s',referCfg (s w) a=some s' := by
    have H := hE w
    cases e : referCfg (s w) a with
    | none => simp only [e,h,Option.map_none,Option.map_some,reduceCtorEq] at H
    | some x => exact ⟨x,rfl⟩
  choose s' hs' using exist
  refine ⟨s',⟨?_,?_,?_⟩,hs'⟩
  · intro w
    have H := hE w
    rw [h,hs' w,Option.map_some,Option.map_some] at H
    exact Option.some.inj H
  · have e : (fun w=>(toLp 2 (s' w).row.center : E))=(fun w=>loadCenter (s w) a) :=
      funext (fun w=>(ref_fields (hs' w)).2)
    rw [e]
    exact F.stored a
  · intro b
    have e : (fun w=>loadCenter (s' w) b)=(fun w=>loadCenter (s w) b) := by
      funext w
      simp only [loadCenter,(ref_fields (hs' w)).1]
    rw [e]
    exact F.stored b

private theorem layout_scope {p : ℕ} {a b : Config p d} (h : layout a=layout b) :
    a.scope.length=b.scope.length := by
  simpa only [Function.comp_apply,layout,scopeLabels,List.length_map] using
    (congrArg (List.length ∘ Layout.scope) h)

theorem output {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}
    {cfg : Config p d} {s : Ω→Config p d} (F : Family μ cfg s)
    (q L : ℝ) (S G : Ω→E) (hS : MemLp S 2 μ) (hG : MemLp G 2 μ) (i : Clock p) :
    Family μ (outputCfg cfg (gridRows q L cfg 0 0) i)
      (fun w=>outputCfg (s w) (gridRows q L (s w) (ofLp (S w)) (ofLp (G w))) i) := by
  let T := fun w=>gridRows q L (s w) (ofLp (S w)) (ofLp (G w))
  let child := fun w=>outputCfg (s w) (T w) i
  let R := VisitScales.R q (cfg.row.radius*cfg.row.speed)
  have hGrid (j : Cube p) : MemLp (fun w=>(toLp 2 (T w j).center : E)) 2 μ := by
    let α := tAt p R j/VisitShift.endpoint R
    let β := cfg.row.radius*θAt p R L j
    have e : (fun w=>(toLp 2 (T w j).center : E))=
        fun w=>(toLp 2 (s w).row.center : E)+α • S w+β • G w := by
      funext w
      have hr : (s w).row.radius=cfg.row.radius := congrArg (Label.r ∘ Layout.row) (F.layout w)
      have hd : (s w).row.speed=cfg.row.speed := congrArg (Label.δ ∘ Layout.row) (F.layout w)
      simp only [T,gridRows,α,β,R,hr,hd,WithLp.toLp_add,WithLp.toLp_smul,WithLp.toLp_ofLp]
    rw [e]
    exact (F.center.add (hS.const_smul α)).add (hG.const_smul β)
  refine ⟨(fun w=>VisitGaussianOffTreeLayout.output q L (F.layout w) (ofLp (S w)) (ofLp (G w)) 0 0 i),
    hGrid (outIndex i),?_⟩
  rintro ⟨n,key⟩
  have hlen w := layout_scope (F.layout w)
  by_cases h:n<cfg.scope.length
  · have e : (fun w=>loadCenter (child w) (n,key))=(fun w=>loadCenter (s w) (n,key)) := by
      funext w
      unfold loadCenter
      change (((s w).scope++[_] : Scope p d).getRow (n,key)).elim _ _ =_
      rw [Scope.getRow_append_of_inside _ _ _ ((hlen w).symm ▸ h)]
    rw [e]
    exact F.stored (n,key)
  · by_cases he:n=cfg.scope.length
    · cases key with
      | inl j =>
        have e : (fun w=>loadCenter (child w) (n,Sum.inl j))=(fun _=>0 : Ω→E) := by
          funext w
          unfold loadCenter
          change (((s w).scope++[_] : Scope p d).getRow (n,Sum.inl j)).elim _ _ =_
          rw [show n=(s w).scope.length by rwa [hlen w],Scope.getRow_append_index]
          rfl
        rw [e]
        exact MemLp.zero'
      | inr j =>
        have e : (fun w=>loadCenter (child w) (n,Sum.inr j))=
            fun w=>(toLp 2 (T w j).center : E) := by
          funext w
          unfold loadCenter
          change (((s w).scope++[_] : Scope p d).getRow (n,Sum.inr j)).elim _ _ =_
          rw [show n=(s w).scope.length by rwa [hlen w],Scope.getRow_append_index]
          rfl
        rw [e]
        exact hGrid j
    · have e : (fun w=>loadCenter (child w) (n,key))=(fun _=>0 : Ω→E) := by
        funext w
        unfold loadCenter
        rw [Scope.getRow_of_outside]
        · rfl
        · change ((s w).scope++[_] : Scope p d).length≤n
          simp only [List.length_append,List.length_singleton,hlen w]
          omega
      rw [e]
      exact MemLp.zero'

private theorem mem_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (C : Data d)
    (g : Vec d→Vec d) (n : Ω→Noise C.p d) (k : ℕ)
    {cfg : Config C.p d} {s : Ω→Config C.p d} (F : Family μ cfg s)
    (hN : ∀ p r,MemLp (fun w=>(toLp 2 (n w p r) : E)) 2 μ)
    (hRef : ∀ a∈activeRefs cfg.row,
      MemLp (fun w=>(toLp 2 (execRef C g (n w) k (s w) a.1).value : E)) 2 μ) :
    MemLp (fun w=>(toLp 2 (execShift C g (n w) k (s w)) : E)) 2 μ := by
  let R:=VisitScales.R C.q (cfg.row.radius*cfg.row.speed)
  let v:=ForceTree.noiseVariance (outputWeight C.p) k
  let c:=cfg.row.radius*Real.sqrt ((VisitShift.endpoint R)^2-v*shiftNorm cfg.scope cfg.row^2)
  let T:=fun a : Addr C.p×ℝ => fun w=>a.2 • (toLp 2 (execRef C g (n w) k (s w) a.1).value : E)
  have hA : ∀ w,activeRefs (s w).row=activeRefs cfg.row :=
    fun w=>VisitGaussianOffTreeLayout.active (F.layout w)
  have hr : ∀ w,(s w).row.radius=cfg.row.radius := fun w=>congrArg (Label.r ∘ Layout.row) (F.layout w)
  have hd : ∀ w,(s w).row.speed=cfg.row.speed := fun w=>congrArg (Label.δ ∘ Layout.row) (F.layout w)
  have hP : ∀ w,(s w).path=cfg.path := fun w=>congrArg Layout.path (F.layout w)
  have hD : ∀ w,shiftNorm (s w).scope (s w).row=shiftNorm cfg.scope cfg.row :=
    fun w=>VisitGaussianOffTreeCreatorError.shiftNorm_eq (F.layout w)
  have hEq : (fun w=>(toLp 2 (execShift C g (n w) k (s w)) : E))=
      fun w=>((activeRefs cfg.row).map (fun a=>T a w)).sum+c • (toLp 2 (n w cfg.path .shift) : E) := by
    funext w
    simp only [execShift,R,v,c,WithLp.toLp_add,WithLp.toLp_smul,
      ColdStartV13.VisitGaussianV0704Step13NativeError.accumulate_sum,
      ColdStartV13.VisitGaussianV0704Step13NativeError.toLp_list_sum,List.map_map,Function.comp_def,
      T,hA w,hr w,hd w,hP w,hD w]
  rw [hEq]
  have hF : ∀ a∈activeRefs cfg.row,MemLp (T a) 2 μ := fun a ha=>(hRef a ha).const_smul a.2
  have hl (l : List (Addr C.p×ℝ)) (h : ∀a∈l,MemLp (T a) 2 μ) :
      MemLp (fun w=>(l.map (fun a=>T a w)).sum) 2 μ := by
    induction l with
    | nil => exact MemLp.zero'
    | cons x xs ih =>
      exact (h x (List.mem_cons_self)).add
        (ih (fun a ha=>h a (List.mem_cons_of_mem x ha)))
  exact (hl _ hF).add ((hN cfg.path .shift).const_smul c)

end
end ColdStartV13.VisitGaussianV0704Step41ExecutedFormalL2
#print axioms ColdStartV13.VisitGaussianV0704Step41ExecutedFormalL2.reference
#print axioms ColdStartV13.VisitGaussianV0704Step41ExecutedFormalL2.output
