import ColdStartV13.VisitGaussianV0704Step68ActualStoreCap
import ColdStartV13.VisitGaussianV0704Step61NativeCreatorRMS

open private ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry
  from ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
namespace ColdStartV13.VisitGaussianV0704Step69TerminalDisplacement
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS (rank)
open ColdStartV13.VisitGaussianV0704Step58FixedCoefficientArray (Local c scaleAt actual_l1)
open ColdStartV13.VisitGaussianV0704Step60NativeDiscrepancy (datum)
open ColdStartV13.VisitGaussianV0704Step61NativeCreatorRMS (Native Δ)
open ColdStartV13.VisitGaussianV0704Step62ActualSavedForce (used using_real_row)
open ColdStartV13.VisitGaussianV0704Step64StoreEnvelope (cmp)
open ColdStartV13.VisitGaussianV0704Step66CenterMomentBranches (M)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitGaussianInitialMismatch (rms mem_linear linear_error)
open MeasureTheory WithLp Finset
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "μ" => baseMeasure d

abbrev displacement (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) (w : Realization d) : E :=
  (toLp 2 (ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j w).2.2.exec.row.center : E)-
    center (cmp C B g X P t g₁ g₂ j w)

private theorem active_sum {p : ℕ} (l : List (Addr p×ℝ)) (Q : Addr p→E) :
    ((l.filter (fun a=>decide (a.2≠0))).map (fun a=>a.2 • Q a.1)).sum=
      (l.map (fun a=>a.2 • Q a.1)).sum := by
  let test : Addr p×ℝ→Bool := fun a=>decide (a.2≠0)
  let f : Addr p×ℝ→E := fun a=>a.2 • Q a.1
  change ((l.filter test).map f).sum=(l.map f).sum
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a.2=0
    · have hF : ¬test a := fun ht=>(of_decide_eq_true ht) h
      have e : (a::l).filter test=l.filter test :=
        List.filter_cons_of_neg (p:=test) (a:=a) (l:=l) hF
      have hz : f a=0 := by simp only [f,h,zero_smul]
      rw [e,ih,List.map_cons,List.sum_cons,hz,zero_add]
    · have hF : test a := decide_eq_true h
      have e : (a::l).filter test=a::l.filter test :=
        List.filter_cons_of_pos (p:=test) (a:=a) (l:=l) hF
      rw [e]
      change f a+((l.filter test).map f).sum=f a+(l.map f).sum
      rw [ih]

/-- The terminal correction uses the same saved original forces
as its literal nonzero native row, not forces evaluated at Y. -/
theorem correction (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) (w : Realization d) :
    readCorrection (cmp C B g X P t g₁ g₂ j w)=
      ∑ i : Local j,c j i • used (cmp C B g X P t g₁ g₂ j w)
        (rowAt ((nominal C B).get j).2.2.exec i).1 := by
  let v := ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j w
  let s := v.2.2.cmp
  let x := ((nominal C B).get j).2.2.exec
  have L : layout s.cfg=layout x:=v.2.2.hLayout.symm.trans
    (at_label C B g (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w) j)
  have e := VisitGaussianOffTreeLayout.active L
  have hCover : s.cfg.scope.Covers s.cfg.row := (shapes C v.2.2.hCmp.1).1.1.1
  have hUsed {ad : Addr C.p×ℝ} (h : ad∈activeRefs x.row) : used s ad.1=s.forces ad.1 := by
    have hh : ad∈s.cfg.row.refs := List.mem_of_mem_filter (e.symm ▸ h)
    have he : (s.cfg.scope.getRow ad.1).isSome=true := hCover ad hh
    cases hx : s.cfg.scope.getRow ad.1 with
    | none =>
      have hFalse : (none : Option (Stored C.p d)).isSome=true := hx ▸ he
      cases hFalse
    | some r => exact using_real_row hx
  change readCorrection s=_
  unfold readCorrection
  rw [←active_sum s.cfg.row.refs s.forces,show (s.cfg.row.refs.filter fun a=>decide (a.2≠0))=
    activeRefs x.row from e]
  calc
    _ = ∑ i : Local j,c j i • s.forces (rowAt x i).1 := by
      rw [Fin.sum_univ_def]
      simp only [List.finRange,List.map_ofFn,Function.comp_def,c,rowAt,List.get_eq_getElem]
      exact congrArg List.sum (List.ofFn_getElem_eq_map (activeRefs x.row)
        (fun a : Addr C.p×ℝ => a.2 • s.forces a.1)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change c j i • s.forces (rowAt x i).1=c j i • used s (rowAt x i).1
      have hThis : used s (rowAt x i).1=s.forces (rowAt x i).1 :=
        hUsed (show rowAt x i∈activeRefs x.row from List.get_mem _ _)
      exact congrArg (fun f : E=>c j i • f) hThis.symm

theorem actual (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (g : Vec d→Vec d) {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (hmode₀ : ∀ y,C.U 0≤C.U y) (X P : E) (t : ℕ) (g₁ g₂ : ℝ)
    (A : Native C B g X P t g₁ g₂) (j : I C B) :
    MemLp (displacement C B g X P t g₁ g₂ j) 2 μ ∧
      rms μ (displacement C B g X P t g₁ g₂ j)≤
        Δ C B g X P t g₁ g₂ j+(C.q^18)⁻¹*scaleAt j*(C.q^5)⁻¹*M X P := by
  let Q := fun (i : Local j) (w : Realization d) => used (cmp C B g X P t g₁ g₂ j w)
      (rowAt ((nominal C B).get j).2.2.exec i).1
  let F := datum C B g X P t g₁ g₂ j
  let Z := displacement C B g X P t g₁ g₂ j
  let N := (C.q^5)⁻¹*M X P
  have hN : 0≤N := by
    unfold N
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg C.frame.q_pos.le _)) (by unfold M;positivity)
  have hQ (i : Local j) : MemLp (Q i) 2 μ ∧ rms μ (Q i)≤N :=
    (VisitGaussianV0704Step68ActualStoreCap.per_row C B bank g hg hmode₀ X P t g₁ g₂ j).2 _
  have hEq (w : Realization d) : Z w=F w+∑ i : Local j,(-c j i) • Q i w := by
    let v := ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS.entry C B g X P t g₁ g₂ j w
    let Y : E := toLp 2 v.2.2.exec.row.center
    let x : E := toLp 2 v.2.2.cmp.cfg.row.center
    let BQ : E := ∑ i : Local j,c j i • Q i w
    have hC : center (cmp C B g X P t g₁ g₂ j w)=x+BQ := by
      change x+readCorrection (cmp C B g X P t g₁ g₂ j w)=x+BQ
      exact congrArg (fun f : E=>x+f) (correction C B g X P t g₁ g₂ j w)
    have hF : F w=Y-x := rfl
    have hZ : Z w=Y-center (cmp C B g X P t g₁ g₂ j w) := rfl
    have hSum : (∑ i : Local j,(-c j i) • Q i w)=-BQ := by
      unfold BQ
      simp only [neg_smul,Finset.sum_neg_distrib]
    calc
      Z w=Y-(x+BQ) := by rw [hZ,hC]
      _ = (Y-x)+ -BQ := (sub_add_eq_sub_sub _ _ _).trans (sub_eq_add_neg _ _)
      _ = _ := by rw [hF,hSum]
  have hZ := mem_linear μ (fun i : Local j=>-c j i) Q F Z (fun i=>(hQ i).1) (A.finite j) hEq
  refine ⟨hZ,(linear_error μ (fun i : Local j=>-c j i) Q (fun i=>(hQ i).1)
    F Z (A.finite j) hZ hEq).trans ?_⟩
  simp only [abs_neg]
  rw [mul_assoc ((C.q^18)⁻¹*scaleAt j) (C.q^5)⁻¹ (M X P)]
  change rms μ F+(∑ i : Local j,|c j i| * rms μ (Q i))≤rms μ F+((C.q^18)⁻¹*scaleAt j)*N
  refine add_le_add (le_refl (rms μ F)) ?_
  calc
    _ ≤ ∑ i : Local j,|c j i| * N := Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hQ i).2 (abs_nonneg _))
    _ = (∑ i : Local j,|c j i|)*N := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (actual_l1 C B j) hN

end
end ColdStartV13.VisitGaussianV0704Step69TerminalDisplacement
#print axioms ColdStartV13.VisitGaussianV0704Step69TerminalDisplacement.correction
#print axioms ColdStartV13.VisitGaussianV0704Step69TerminalDisplacement.actual
