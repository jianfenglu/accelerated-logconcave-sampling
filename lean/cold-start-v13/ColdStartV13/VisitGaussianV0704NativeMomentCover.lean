import ColdStartV13.VisitGaussianV0704Step47TraceMomentBranches
import ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex

open private ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout
  from ColdStartV13.VisitGaussianV0704Step34CursorTrace
open private ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex.unique_by_path
  from ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex
namespace ColdStartV13.VisitGaussianV0704NativeMomentCover
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse ColdStartV13.VisitGaussianV0704Step16PairedTree
open ColdStartV13.VisitGaussianV0704Step17FixedTrace ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step34CursorTrace ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitArrayConditioning MeasureTheory WithLp
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "L2" => VisitGaussianV0704Step47TraceMomentBranches.Good

/-- A separate deterministic certificate may be carried along the same
native visits. For pure integrability no additional certificate is
required; the separate creator proof instantiates this with its stamp. -/
structure AddOn (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (P : E) (t : ℕ) (g₁ g₂ : ℝ) where
  cert : ∀ {b k : ℕ},Tracked C P t g₁ g₂ b k→Prop
  root : ∀ (X : E) (i : Clock C.p),cert (VisitGaussianV0704Step34CursorTrace.root C X P t g₁ g₂ i)
  reference : ∀ {b k : ℕ} {U : Tracked C P t g₁ g₂ b (k+1)}
    {V : Tracked C P t g₁ g₂ (b+1) k} (j : Ref U.cfg),
    (∀ w,V.run w=VisitGaussianV0704Step16PairedTree.reference C (U.run w) (selectReference U j w)) →
    cert U→cert V
  output : ∀ {b k : ℕ} {U : Tracked C P t g₁ g₂ b (k+1)}
    {V : Tracked C P t g₁ g₂ (b+1) k} (j : Clock C.p),
    (∀ w,V.run w=VisitGaussianV0704Step16PairedTree.output C B g (CNoise C P t g₁ g₂ w) (U.run w) j) →
    cert U→cert V

def noStamp (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (P : E)
    (t : ℕ) (g₁ g₂ : ℝ) : AddOn C B g P t g₁ g₂ where
  cert := fun {_ _} _=>True
  root := by intros;trivial
  reference := by intros;trivial
  output := by intros;trivial

private theorem reference_aux (C : Data d) {b k : ℕ} (v : Paired C b (k+1))
    (a : {a : Addr C.p×ℝ // a ∈ activeRefs v.exec.row}) :
    (VisitGaussianV0704Step16PairedTree.reference C v a).exec.task=.auxiliary := by
  have h := (reference_fields C v a).1
  unfold referCfg at h
  cases he : v.exec.scope.getRow a.val.1 with
  | none => simp only [he,Option.map_none,reduceCtorEq] at h
  | some row =>
    have e := Option.some.inj (by simpa only [he,Option.map_some] using h)
    exact (congrArg Config.task e).symm

set_option maxHeartbeats 570000 in
/-- Integrability follows the actual trace's causal order of entry,
not the backward order where weighted errors will be compared. -/
theorem cover (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B) (g : Vec d→Vec d)
    {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    {P : E} {t : ℕ} {g₁ g₂ : ℝ} (A : AddOn C B g P t g₁ g₂) (k b : ℕ) (U : Tracked C P t g₁ g₂ b k)
    (hU : L2 U) (hS : A.cert U) (hT : U.cfg.task≠.decode)
    (w₀ : Realization d) (u : Entry C)
    (hu : u∈trace C B g (CNoise C P t g₁ g₂ w₀) k b (U.run w₀)) :
    ∃ k' b',∃ V : Tracked C P t g₁ g₂ b' k',
      L2 V ∧ A.cert V ∧ V.cfg.task≠.decode ∧ u=⟨k',b',V.run w₀⟩ ∧ ∀w,⟨k',b',V.run w⟩∈
        trace C B g (CNoise C P t g₁ g₂ w) k b (U.run w) := by
  classical
  induction k generalizing b with
  | zero =>
    have h : u=⟨0,b,U.run w₀⟩ := List.mem_singleton.mp hu
    exact ⟨0,b,U,hU,hS,hT,h,fun _=>List.mem_cons_self⟩
  | succ k ih =>
    rw [trace,List.cons_append,List.mem_cons] at hu
    rcases hu with hu|hu
    · refine ⟨k+1,b,U,hU,hS,hT,hu,?_⟩
      intro w
      rw [trace,List.cons_append]
      exact List.mem_cons_self
    rcases List.mem_append.mp hu with hr|ho
    · obtain ⟨a,_,ha⟩:=List.mem_flatMap.mp hr
      have hm : a.val∈activeRefs U.cfg.row := by
        rw [←VisitGaussianOffTreeLayout.active (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout U w₀)]
        exact a.property
      obtain ⟨j,haj⟩:=List.mem_iff_get.mp hm
      have he : selectReference U j w₀=a := Subtype.ext haj
      obtain ⟨V,mV,hV⟩:=VisitGaussianV0704Step47TraceMomentBranches.reference C B bank U hU j
      rw [←he,←hV w₀] at ha
      have hVt : V.cfg.task≠.decode := by
        have htV : (V.run w₀).exec.task=V.cfg.task :=
          congrArg Layout.task (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V w₀)
        rw [←htV,hV w₀,reference_aux]
        decide
      have hVS := A.reference j hV hS
      obtain ⟨k',b',T,mT,sT,tT,e,hT⟩:=ih (b+1) V mV hVS hVt ha
      refine ⟨k',b',T,mT,sT,tT,e,?_⟩
      intro w
      rw [trace,List.cons_append]
      apply List.mem_cons_of_mem
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨selectReference U j w,by simp,
        by rw [←hV w];exact hT w⟩
    · obtain ⟨i,hi,hO⟩:=List.mem_flatMap.mp ho
      have ht (w : Realization d) : (U.run w).exec.task=U.cfg.task :=
        congrArg Layout.task (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout U w)
      rw [ht w₀] at hi
      obtain ⟨V,mV,hV⟩:=VisitGaussianV0704Step47TraceMomentBranches.output C B bank g hg U hU hT i hi
      rw [←hV w₀] at hO
      have hVt : V.cfg.task≠.decode := by
        have htV : (V.run w₀).exec.task=V.cfg.task :=
          congrArg Layout.task (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V w₀)
        rw [←htV,hV w₀]
        change (U.run w₀).exec.task≠.decode
        rwa [ht w₀]
      have hVS := A.output i hV hS
      obtain ⟨k',b',T,mT,sT,tT,e,hT⟩:=ih (b+1) V mV hVS hVt hO
      refine ⟨k',b',T,mT,sT,tT,e,?_⟩
      intro w
      rw [trace,List.cons_append]
      apply List.mem_cons_of_mem
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨i,by rwa [ht w],by rw [←hV w];exact hT w⟩

theorem indexed (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B) (g : Vec d→Vec d)
    {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (A : AddOn C B g P t g₁ g₂) (j : I C B) :
    ∃ k b,∃ V : Tracked C P t g₁ g₂ b k,
      L2 V ∧ A.cert V ∧ V.cfg.task≠.decode ∧ ∀w,
        entryAt C B g (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w) j=⟨k,b,V.run w⟩ := by
  let n := CNoise C P t g₁ g₂
  let Z := CRoot C P t g₁ g₂
  let w₀ : Realization d := fun _=>0
  let wj := fun w : Realization d=>entryAt C B g (n w) X (Z w) j
  have hm (w : Realization d) : wj w∈forest C B g (n w) X (Z w) := List.get_mem _ _
  obtain ⟨i,hi,hCall⟩:=List.mem_flatMap.mp (hm w₀)
  let U := VisitGaussianV0704Step34CursorTrace.root C X P t g₁ g₂ i
  have hU : L2 U := VisitGaussianV0704Step47TraceMomentBranches.root C X P t g₁ g₂ i
  have hS : A.cert U := A.root X i
  have hUT : U.cfg.task≠.decode := by
    change Task.physical≠Task.decode
    decide
  obtain ⟨k,b,V,mV,sV,tV,e,h⟩:=cover C B bank g hg A (C.k/2-1) 0 U hU hS hUT w₀ (wj w₀) hCall
  refine ⟨k,b,V,mV,sV,tV,?_⟩
  intro w
  have hf : (⟨k,b,V.run w⟩ : Entry C)∈forest C B g (n w) X (Z w) :=
    List.mem_flatMap.mpr ⟨i,hi,h w⟩
  have hl x : label (wj x)=label ((nominal C B).get j) := at_label C B g (n x) X (Z x) j
  have hk : label (⟨k,b,V.run w⟩ : Entry C)=label ⟨k,b,V.run w₀⟩ :=
    (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V w).trans (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V w₀).symm
  have hp : label (wj w)=label ⟨k,b,V.run w⟩ :=
    (hl w).trans ((hl w₀).symm.trans ((congrArg VisitGaussianV0704Step20WeightedIndex.label e).trans hk.symm))
  exact ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex.unique_by_path C B g (n w) X (Z w) (hm w) hf (congrArg Layout.path hp)

end
end ColdStartV13.VisitGaussianV0704NativeMomentCover
#print axioms ColdStartV13.VisitGaussianV0704NativeMomentCover.cover
#print axioms ColdStartV13.VisitGaussianV0704NativeMomentCover.indexed
