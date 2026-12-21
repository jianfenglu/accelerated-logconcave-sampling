import ColdStartV13.VisitGaussianV0704Step66CenterMomentBranches
import ColdStartV13.VisitGaussianV0704NativeOutputHead

open private ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout
  from ColdStartV13.VisitGaussianV0704Step34CursorTrace
open private ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex.unique_by_path
  from ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex
open private ColdStartV13.VisitGaussianV0704NativeMomentCover.reference_aux
  from ColdStartV13.VisitGaussianV0704NativeMomentCover
namespace ColdStartV13.VisitGaussianV0704Step67TraceCenterMaximum
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step16PairedTree
open ColdStartV13.VisitGaussianV0704Step17FixedTrace ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step34CursorTrace
open ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2 (stored)
open ColdStartV13.VisitGaussianV0704Step47TraceMomentBranches (Good)
open ColdStartV13.VisitGaussianV0704Step50StoredCreatorBudget (Bounded mono)
open ColdStartV13.VisitGaussianV0704Step64StoreEnvelope (cmp Xmax loadX)
open ColdStartV13.VisitGaussianV0704Step66CenterMomentBranches (inc inc_nonneg)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitRMS (rms)
open MeasureTheory WithLp Finset
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "μ" => baseMeasure d

set_option maxHeartbeats 690000 in
/-- True forward induction over the literal native visit tree. An
output pays one new table budget; a reference pays no new table.
Strengthen both to the original visit-depth upper bound. -/
theorem cover (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (g : Vec d→Vec d) {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (hmode₀ : ∀ y,C.U 0≤C.U y) (X P : E) (t : ℕ) (g₁ g₂ : ℝ)
    (k b : ℕ) (U : Tracked C P t g₁ g₂ b k) (hU : Good U)
    (hB : Bounded μ (fun w=>(U.run w).cmp) (((b:ℝ)+1)*inc C B g X P t g₁ g₂))
    (hT : U.cfg.task≠.decode)
    (hForest : ∀ w e,e∈trace C B g (CNoise C P t g₁ g₂ w) k b (U.run w)→
      e∈forest C B g (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w))
    (w₀ : Realization d) (e : Entry C)
    (he : e∈trace C B g (CNoise C P t g₁ g₂ w₀) k b (U.run w₀)) :
    ∃ k' b',∃ V : Tracked C P t g₁ g₂ b' k',
      Bounded μ (fun w=>(V.run w).cmp) (((b':ℝ)+1)*inc C B g X P t g₁ g₂) ∧
      e=⟨k',b',V.run w₀⟩ ∧ ∀w,⟨k',b',V.run w⟩∈
        trace C B g (CNoise C P t g₁ g₂ w) k b (U.run w) := by
  classical
  let α := inc C B g X P t g₁ g₂
  have hα := inc_nonneg C B g X P t g₁ g₂
  induction k generalizing b with
  | zero =>
    have hId : e=⟨0,b,U.run w₀⟩ := List.mem_singleton.mp he
    exact ⟨0,b,U,hB,hId,fun _=>List.mem_cons_self⟩
  | succ k ih =>
    rw [trace,List.cons_append,List.mem_cons] at he
    rcases he with he|he
    · exact ⟨k+1,b,U,hB,he,fun w=>
        VisitGaussianV0704Step38FixedChildIndex.trace_root C B g (CNoise C P t g₁ g₂ w) (k+1) b (U.run w)⟩
    rcases List.mem_append.mp he with Hr|Ho
    · obtain ⟨a,_,ha⟩:=List.mem_flatMap.mp Hr
      have hm : a.val∈activeRefs U.cfg.row := by
        rw [←VisitGaussianOffTreeLayout.active (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout U w₀)]
        exact a.property
      obtain ⟨j,haj⟩:=List.mem_iff_get.mp hm
      have hj : selectReference U j w₀=a := Subtype.ext haj
      obtain ⟨V,mV,hV⟩:=VisitGaussianV0704Step47TraceMomentBranches.reference C B bank U hU j
      rw [←hj,←hV w₀] at ha
      have hTask : V.cfg.task≠.decode := by
        have htV : (V.run w₀).exec.task=V.cfg.task :=
          congrArg Layout.task (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V w₀)
        rw [←htV,hV w₀,ColdStartV13.VisitGaussianV0704NativeMomentCover.reference_aux]
        decide
      have hRef := VisitGaussianV0704Step66CenterMomentBranches.reference C j hV hB
      have hVBound : Bounded μ (fun w=>(V.run w).cmp) ((((b+1:ℕ):ℝ)+1)*α) := by
        exact mono hRef (mul_le_mul_of_nonneg_right (by
          rw [Nat.cast_add,Nat.cast_one];linarith) hα)
      have embed w q (hh : q∈trace C B g (CNoise C P t g₁ g₂ w) k (b+1) (V.run w)) :
          q∈trace C B g (CNoise C P t g₁ g₂ w) (k+1) b (U.run w) := by
        rw [trace,List.cons_append]
        apply List.mem_cons_of_mem
        apply List.mem_append_left
        exact List.mem_flatMap.mpr ⟨selectReference U j w,by simp,by rw [←hV w];exact hh⟩
      obtain ⟨k',b',T,hT,e₀,h'⟩:=ih (b+1) V mV hVBound hTask
        (fun w q hq=>hForest w q (embed w q hq)) ha
      exact ⟨k',b',T,hT,e₀,fun w=>embed w _ (h' w)⟩
    · obtain ⟨i,hi,hh⟩:=List.mem_flatMap.mp Ho
      have ht (w : Realization d) : (U.run w).exec.task=U.cfg.task :=
        congrArg Layout.task (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout U w)
      rw [ht w₀] at hi
      obtain ⟨V,mV,hV⟩:=VisitGaussianV0704Step47TraceMomentBranches.output C B bank g hg U hU hT i hi
      rw [←hV w₀] at hh
      have hTask : V.cfg.task≠.decode := by
        have htV : (V.run w₀).exec.task=V.cfg.task :=
          congrArg Layout.task (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V w₀)
        rw [←htV,hV w₀]
        change (U.run w₀).exec.task≠.decode
        rwa [ht w₀]
      have embed w q (hh : q∈trace C B g (CNoise C P t g₁ g₂ w) k (b+1) (V.run w)) :
          q∈trace C B g (CNoise C P t g₁ g₂ w) (k+1) b (U.run w) := by
        rw [trace,List.cons_append]
        apply List.mem_cons_of_mem
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨i,by rwa [ht w],by rw [←hV w];exact hh⟩
      have hChild w : (⟨k,b+1,V.run w⟩ : Entry C)∈
          forest C B g (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w) :=
        hForest w _ (embed w _ (VisitGaussianV0704Step38FixedChildIndex.trace_root
          C B g (CNoise C P t g₁ g₂ w) k (b+1) (V.run w)))
      have hNext := VisitGaussianV0704Step66CenterMomentBranches.output C B bank g hg hmode₀
        X P t g₁ g₂ hU hT i hV hChild (mul_nonneg (by positivity) hα) hB
      have hVBound : Bounded μ (fun w=>(V.run w).cmp) ((((b+1:ℕ):ℝ)+1)*α) := by
        convert hNext using 1
        push_cast
        ring
      obtain ⟨k',b',T,mT,e,hT'⟩:=ih (b+1) V mV hVBound hTask
        (fun w q hq=>hForest w q (embed w q hq)) hh
      exact ⟨k',b',T,mT,e,fun w=>embed w _ (hT' w)⟩

/-- The entire saved-center maximum over the actual executed
parallel comparison input is at most K affine creator increments.
No error-weight inequality, recursion accuracy or terminal moment
bound feeds this estimate. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (g : Vec d→Vec d) {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (hmode₀ : ∀ y,C.U 0≤C.U y) (X P : E) (t : ℕ) (g₁ g₂ : ℝ) :
    Xmax C B g X P t g₁ g₂≤(C.k:ℝ)*inc C B g X P t g₁ g₂ := by
  let α:=inc C B g X P t g₁ g₂
  have hα := inc_nonneg C B g X P t g₁ g₂
  let n := CNoise C P t g₁ g₂
  let z := CRoot C P t g₁ g₂
  have hAt (j : I C B) : Bounded μ (cmp C B g X P t g₁ g₂ j) ((C.k:ℝ)*α) := by
    let w₀ : Realization d:=fun _=>0
    have hi : entryAt C B g (n w₀) X (z w₀) j∈forest C B g (n w₀) X (z w₀) := List.get_mem _ _
    obtain ⟨i,hI,hJ⟩:=List.mem_flatMap.mp hi
    let U := VisitGaussianV0704Step34CursorTrace.root C X P t g₁ g₂ i
    have hU := VisitGaussianV0704Step47TraceMomentBranches.root C X P t g₁ g₂ i
    have hA : Bounded μ (fun w=>(U.run w).cmp) ((((0:ℕ):ℝ)+1)*α) := by
      rw [Nat.cast_zero,zero_add,one_mul]
      change Bounded μ (fun w=>VisitGaussianOffTreeCompareRoot.initial C .physical X (CRoot C P t g₁ g₂ w) i) α
      exact VisitGaussianV0704Step66CenterMomentBranches.root C B bank g hg hmode₀ X P t g₁ g₂ i hI
    have hUT : U.cfg.task≠.decode := by
      change Task.physical≠Task.decode
      decide
    obtain ⟨k,b,V,hV,e,h⟩:=cover C B bank g hg hmode₀ X P t g₁ g₂ (C.k/2-1) 0 U
      hU hA hUT (fun w x hx=>List.mem_flatMap.mpr ⟨i,hI,hx⟩)
      w₀ (entryAt C B g (n w₀) X (z w₀) j) hJ
    have h' w : (⟨k,b,V.run w⟩ : Entry C)∈forest C B g (n w) X (z w) :=
      List.mem_flatMap.mpr ⟨i,hI,h w⟩
    have hs (w : Realization d) : entryAt C B g (n w) X (z w) j=⟨k,b,V.run w⟩ := by
      have A := at_label C B g (n w) X (z w) j
      have A₀ := at_label C B g (n w₀) X (z w₀) j
      rw [e] at A₀
      have B₀ := (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V w₀).trans
        (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V w).symm
      exact ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex.unique_by_path C B g (n w) X (z w) (List.get_mem _ _) (h' w)
        (congrArg Layout.path (A.trans (A₀.symm.trans B₀)))
    have hState : cmp C B g X P t g₁ g₂ j=(fun w=>(V.run w).cmp) := by
      funext w
      change (entryAt C B g (n w) X (z w) j).2.2.cmp=_
      rw [hs w]
    rw [hState]
    have hm : b+1≤C.k := by have := V.cursor.family.ready.2;omega
    exact mono hV (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hα)
  change Finset.univ.sup' Finset.univ_nonempty _≤_
  apply Finset.sup'_le
  intro j _
  rcases j with _|⟨j,a⟩
  · exact mul_nonneg (by positivity) hα
  cases a with
  | none => exact (hAt j).center
  | some a => exact (hAt j).saved _

end
end ColdStartV13.VisitGaussianV0704Step67TraceCenterMaximum
#print axioms ColdStartV13.VisitGaussianV0704Step67TraceCenterMaximum.cover
#print axioms ColdStartV13.VisitGaussianV0704Step67TraceCenterMaximum.actual
