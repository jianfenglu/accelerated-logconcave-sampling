import ColdStartV13.VisitGaussianV0704Step36IndexedClockPrice
import ColdStartV13.VisitGaussianV0704Step37NativeReturnRecurrence
import ColdStartV13.VisitGaussianV0704Step38FixedChildIndex
import ColdStartV13.VisitGaussianV0704Step39FiniteReturnRMS

open private ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout
  from ColdStartV13.VisitGaussianV0704Step34CursorTrace
namespace ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeReturnRMS ColdStartV13.VisitNoisePathTrace
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianOffTreeSolve
open ColdStartV13.VisitErrorWeights ColdStartV13.VisitScales
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step16PairedTree ColdStartV13.VisitGaussianV0704Step17FixedTrace
open ColdStartV13.VisitGaussianV0704Step20WeightedIndex ColdStartV13.VisitGaussianV0704Step34CursorTrace
open ColdStartV13.VisitGaussianV0704Step36IndexedClockPrice ColdStartV13.VisitGaussianV0704Step37NativeReturnRecurrence
open ColdStartV13.VisitGaussianV0704Step39FiniteReturnRMS
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitRMS (rms)
open ColdStartV13.VisitGaussianSupply MeasureTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => ColdStartV13.VisitArrayConditioning.Space d

private abbrev τ {p d : ℕ} (r : Stored p d) : ℝ := r.radius*r.speed

def rank {C : Data d} {B : ClockBank d} (j : I C B) := ((nominal C B).get j).1
abbrev Call (C : Data d) (B : ClockBank d) := I C B

theorem rank_actual (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (n : Noise C.p d) (X Z : E) (j : I C B) :
    (entryAt C B g n X Z j).1=rank j := by
  have h₁:=rank_path (entryAt C B g n X Z j)
  have h₂:=rank_path ((nominal C B).get j)
  rw [at_label C B g n X Z j] at h₁
  unfold rank
  omega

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

private theorem trace_nondec (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (n : Noise C.p d) (k b : ℕ) (s : Paired C b k) (h : s.exec.task≠.decode)
    (v : Entry C) (hv : v∈trace C B g n k b s) : v.2.2.exec.task≠.decode := by
  induction k generalizing b with
  | zero =>
    have e : v=⟨0,b,s⟩ := List.mem_singleton.mp hv
    subst v
    exact h
  | succ k ih =>
    rw [trace,List.cons_append,List.mem_cons] at hv
    rcases hv with hv|hv
    · subst v
      exact h
    rcases List.mem_append.mp hv with ha|hi
    · obtain ⟨a,_,ha⟩:=List.mem_flatMap.mp ha
      exact ih (b+1) _ (by rw [reference_aux];decide) ha
    · obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hi
      exact ih (b+1) _ h hi

private theorem at_nondec (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (n : Noise C.p d) (X Z : E) (i : I C B) : (entryAt C B g n X Z i).2.2.exec.task≠.decode := by
  have h : entryAt C B g n X Z i∈forest C B g n X Z := List.get_mem _ _
  obtain ⟨j,_,h⟩:=List.mem_flatMap.mp h
  have hT : (VisitGaussianV0704Step16PairedTree.root C X Z .physical j).exec.task≠.decode := by
    change Task.physical≠Task.decode
    decide
  exact trace_nondec C B g n _ _ _ hT _ h

private def entry (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) (w : Realization d) : Entry C :=
  entryAt C B g (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w) j

def err (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) (w : Realization d) : E :=
  difference C B g (CNoise C P t g₁ g₂ w) (entry C B g X P t g₁ g₂ j w)

private def debt (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) (w : Realization d) : E :=
  residual C B (CNoise C P t g₁ g₂ w) (entry C B g X P t g₁ g₂ j w)

set_option maxHeartbeats 450000 in
/-- All legal output children at one positive-rank native visit,
indexed once before the Gaussian realization. They preserve the
original normalized output weights, not reference weights. -/
theorem children (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (g : Vec d→Vec d) (X P : E) (t : ℕ) (g₁ g₂ : ℝ)
    (j : Call C B) (hj : 0<rank j) :
    ∃ m : Clock C.p→Call C B,Function.Injective m ∧
      (∀ i,rank (m i)+1=rank j ∧ weight ((nominal C B).get (m i))=weight ((nominal C B).get j)) ∧
      ∀ w,err C B g X P t g₁ g₂ j w=debt C B g X P t g₁ g₂ j w+
        ∑ i,outputWeight C.p i • err C B g X P t g₁ g₂ (m i) w := by
  classical
  let N := CNoise C P t g₁ g₂
  let Z := CRoot C P t g₁ g₂
  let w₀ : Realization d := fun _=>0
  obtain ⟨k,b,V,hV⟩:=VisitGaussianV0704Step35FixedHistoryIndex.actual C B bank g X P t g₁ g₂ j
  have hK : k=rank j := by
    have h := rank_actual C B g (N w₀) X (Z w₀) j
    rw [hV w₀] at h
    exact h
  have hk : 0<k := hK.symm ▸ hj
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hN (w : Realization d) : (V.run w).exec.task≠.decode := by
    have h := at_nondec C B g (N w) X (Z w) j
    rw [hV w] at h
    exact h
  have ht : V.cfg.task≠.decode := by
    have ht₀ : (V.run w₀).exec.task=V.cfg.task :=
      congrArg Layout.task (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V w₀)
    rw [←ht₀]
    exact hN w₀
  have ix (i : Clock C.p) : i∈outputClocks C.p V.cfg.task := by
    simp only [outputClocks,ht,ite_false,List.mem_finRange]
  choose m hm using fun i=>VisitGaussianV0704Step38FixedChildIndex.fixed C B bank g V X j hV i (ix i)
  have hr (i : Clock C.p) : rank (m i)=k := by
    have he := rank_actual C B g (N w₀) X (Z w₀) (m i)
    rw [hm i w₀] at he
    exact he.symm
  have hI : Function.Injective m := by
    intro i i' h
    have e := (hm i w₀).symm.trans (h ▸ hm i' w₀)
    have hp := congrArg (fun v : Entry C=>v.2.2.exec.path) e
    change Edge.output i.val::(V.run w₀).exec.path =
      Edge.output i'.val::(V.run w₀).exec.path at hp
    exact Fin.ext (Edge.output.inj (List.cons.inj hp).1)
  have hWeight (i : Clock C.p) : weight ((nominal C B).get (m i))=weight ((nominal C B).get j) := by
    let u := V.run w₀
    let Y := VisitGaussianV0704Step16PairedTree.output C B g (N w₀) u i
    have hx := weight_fixed C B g (N w₀) X (Z w₀) j
    have hy := weight_fixed C B g (N w₀) X (Z w₀) (m i)
    rw [hV w₀] at hx
    rw [hm i w₀] at hy
    have hv := valid C u.hExec
    let R := VisitScales.R C.q (τ u.exec.row)
    have hR : 0<R := ratio_pos C hv
    have hR₁ : R≤1/2 := hv.ratio_hi
    have hτ : τ Y.exec.row=U C.q (τ u.exec.row) := by
      change (u.exec.row.radius*scale C.p R C.L (outIndex i))*u.exec.row.speed=U C.q (τ u.exec.row)
      rw [(out_copy C.p1 i hR hR₁ C.L).1,U]
      unfold τ R
      ring
    rw [←hx,←hy]
    change outputs C.q k (τ Y.exec.row)=outputs C.q (k+1) (τ u.exec.row)
    rw [hτ,←show outputs C.q 1 (τ u.exec.row)=U C.q (τ u.exec.row) from rfl,←outputs_add]
  refine ⟨m,hI,(fun i=>⟨by rw [hr i,←hK],hWeight i⟩),?_⟩
  intro w
  have h (i : Clock C.p) : entry C B g X P t g₁ g₂ (m i) w=
      ⟨k,b+1,VisitGaussianV0704Step16PairedTree.output C B g (N w) (V.run w) i⟩ := hm i w
  simp only [err,debt,h,show entry C B g X P t g₁ g₂ j w=⟨k+1,b,V.run w⟩ from hV w]
  exact (internal C B g (N w) (V.run w) (hN w)).trans (add_comm _ _)

/-- Bind exact native return errors to the positive, normalized
finite step. The only remaining input to this purely backward
induction is the actual terminal error's square integrability. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B) (p : ℕ) (cost : Priced.{0} C B p)
    (g : Vec d→Vec d) (X P : E) (t : ℕ) (g₁ g₂ : ℝ)
    (hTerm : ∀ j : Call C B,rank j=0→MemLp (err C B g X P t g₁ g₂ j) 2 (baseMeasure d)) :
    let μ:=baseMeasure d
    let E₁:=err C B g X P t g₁ g₂
    ∃ out : Call C B→Clock C.p→Call C B,
      (∀ j,0<rank j→Function.Injective (out j)) ∧
      (∀ j,0<rank j→∀ i,rank (out j i)+1=rank j ∧
        weight ((nominal C B).get (out j i))=weight ((nominal C B).get j)) ∧
      (∀ j,MemLp (E₁ j) 2 μ) ∧
      ∀ j,0<rank j→ rms μ (E₁ j)≤
        (∑ i,outputWeight C.p i*rms μ (E₁ (out j i)))+((base C)⁻¹)^p := by
  classical
  intro μ E₁
  have hExists (j : Call C B) :
      ∃ out : Clock C.p→Call C B,0<rank j→
        Function.Injective out ∧ (∀ i,rank (out i)+1=rank j ∧
          weight ((nominal C B).get (out i))=weight ((nominal C B).get j)) ∧
        ∀ w,E₁ j w=debt C B g X P t g₁ g₂ j w+∑ i,outputWeight C.p i • E₁ (out i) w := by
    by_cases h : 0<rank j
    · obtain ⟨out,ho,hr,hE⟩:=children C B bank g X P t g₁ g₂ j h
      exact ⟨out,fun _=>⟨ho,hr,hE⟩⟩
    · exact ⟨fun _=>j,fun e=>False.elim (h e)⟩
  choose out hOut using hExists
  have hPrice (j : Call C B) : MemLp (debt C B g X P t g₁ g₂ j) 2 μ ∧
      rms μ (debt C B g X P t g₁ g₂ j)≤((base C)⁻¹)^p :=
    VisitGaussianV0704Step36IndexedClockPrice.actual C B bank p cost g X P t g₁ g₂ j
  have hB := backward μ C.p rank out E₁ (debt C B g X P t g₁ g₂) (((base C)⁻¹)^p)
    (fun j hj i=>((hOut j hj).2.1 i).1) hTerm (fun j _=>hPrice j) (fun j hj=>(hOut j hj).2.2)
  exact ⟨out,(fun j hj=>(hOut j hj).1),(fun j hj=>(hOut j hj).2.1),hB⟩

end
end ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
#print axioms ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.actual
