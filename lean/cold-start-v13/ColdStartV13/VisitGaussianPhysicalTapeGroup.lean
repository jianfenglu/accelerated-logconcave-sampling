import ColdStartV13.VisitGaussianPhysicalFiniteMarks

namespace ColdStartV13.VisitGaussianPhysicalTapeGroup
open MeasureTheory Set
open ColdStartV13.VisitGaussianPhysicalFiniteMarks
noncomputable section
universe u
variable {H : Type u} [MeasurableSpace H]
variable {T : ℕ→Type u} [∀ j,MeasurableSpace (T j)]

/-- Regroup the actual disjoint finite packet array in chronological
order. Each original label is read once, without a new random draw. -/
def group : (n:ℕ)→(H×((i:Fin n)→T i.val))→Tape H T n
  | 0,q => q.1
  | n+1,q => (group n (q.1,fun j=>q.2 j.castSucc),q.2 (Fin.last n))

theorem group_measurable (n : ℕ) : Measurable (group (H:=H) (T:=T) n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have h₁ : Measurable (fun q : H×((i:Fin (n+1))→T i.val)=>fun i : Fin n=>q.2 i.castSucc) :=
      measurable_pi_iff.mpr (fun i=>(measurable_pi_apply i.castSucc).comp measurable_snd)
    exact (ih.comp (measurable_fst.prodMk h₁)).prodMk
      ((measurable_pi_apply (Fin.last n)).comp measurable_snd)

private def splitLast (n : ℕ) :
    ((i:Fin (n+1))→T i.val) ≃ᵐ (((i:Fin n)→T i.val)×T n) where
  toEquiv := (Fin.snocEquiv (fun i : Fin (n+1)=>T i.val)).symm.trans (Equiv.prodComm _ _)
  measurable_toFun :=
    (measurable_pi_iff.mpr (fun i=>(measurable_pi_apply i.castSucc))).prodMk
      (measurable_pi_apply (Fin.last n))
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro i
    change Measurable (fun x : ((j:Fin n)→T j.val)×T n=>
      Fin.snoc (α:=fun j : Fin (n+1)=>T j.val) x.1 x.2 i)
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [Fin.snoc_last] using
        (measurable_snd : Measurable (Prod.snd : (((j:Fin n)→T j.val)×T n)→T n))
    · simpa only [Fin.snoc_castSucc,Fin.val_castSucc,Function.comp_def] using
        ((measurable_pi_apply j).comp (measurable_fst :
          Measurable (Prod.fst : (((j:Fin n)→T j.val)×T n)→(j:Fin n)→T j.val)))

private theorem splitLast_preserving
    (P : (j:ℕ)→Measure (T j)) [∀j,IsProbabilityMeasure (P j)] (n : ℕ) :
    MeasurePreserving (splitLast (T:=T) n)
      (Measure.pi (fun i : Fin (n+1)=>P i.val))
      ((Measure.pi (fun i : Fin n=>P i.val)).prod (P n)) := by
  let e := splitLast (T:=T) n
  apply MeasurePreserving.symm e.symm
  refine ⟨e.symm.measurable,(Measure.pi_eq fun s _=>?_).symm⟩
  have hRect :
      e.symm ⁻¹' (Set.pi Set.univ s) =
        Set.pi Set.univ (fun j : Fin n=>s j.castSucc) ×ˢ s (Fin.last n) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod]
    change (∀ i : Fin (n+1),Fin.snoc (α:=fun j : Fin (n+1)=>T j.val) z.1 z.2 i∈s i) ↔
      (∀ j : Fin n,z.1 j∈s j.castSucc) ∧ z.2∈s (Fin.last n)
    constructor
    · intro h
      refine ⟨fun j=>?_,?_⟩
      · simpa only [Fin.snoc_castSucc] using h j.castSucc
      · simpa only [Fin.snoc_last] using h (Fin.last n)
    · rintro ⟨h₁,h₂⟩ i
      refine Fin.lastCases ?_ (fun j=>?_) i
      · simpa only [Fin.snoc_last] using h₂
      · simpa only [Fin.snoc_castSucc] using h₁ j
  simp only [e.symm.map_apply (Set.pi Set.univ s),hRect,Measure.prod_prod,Measure.pi_pi,
    Fin.prod_univ_castSucc,Fin.val_castSucc,Fin.val_last]

private theorem last_split (η : Measure H) [IsProbabilityMeasure η]
    (P : (j:ℕ)→Measure (T j)) [∀j,IsProbabilityMeasure (P j)] (n : ℕ) :
    let s := fun q : H×((i:Fin (n+1))→T i.val)=>((q.1,fun j : Fin n=>q.2 j.castSucc),q.2 (Fin.last n))
    (η.prod (Measure.pi (fun i : Fin (n+1)=>P i.val))).map s =
      (η.prod (Measure.pi (fun i : Fin n=>P i.val))).prod (P n) := by
  intro s
  let A := Measure.pi (fun i : Fin n=>P i.val)
  let B := Measure.pi (fun i : Fin (n+1)=>P i.val)
  let e := splitLast (T:=T) n
  let a : (H×((i:Fin n)→T i.val))×T n ≃ᵐ H×(((i:Fin n)→T i.val)×T n) :=
    MeasurableEquiv.prodAssoc
  change (η.prod B).map (a.symm ∘ Prod.map id e)=_
  rw [←Measure.map_map a.symm.measurable (measurable_id.prodMap e.measurable),
    ←Measure.map_prod_map _ _ measurable_id e.measurable,Measure.map_id,
    (splitLast_preserving P n).map_eq]
  exact (MeasurePreserving.symm a (measurePreserving_prodAssoc η A (P n))).map_eq

/-- True product input of the chronological replay, with its identical
already revealed cache. This is a deterministic reindex of the
same underlying elementary tape. -/
theorem group_law (η : Measure H) [IsProbabilityMeasure η]
    (P : (j:ℕ)→Measure (T j)) [∀j,IsProbabilityMeasure (P j)] (n : ℕ) :
    (η.prod (Measure.pi (fun i : Fin n=>P i.val))).map (group n)=tapeMeasure η P n := by
  induction n with
  | zero =>
    change (η.prod (Measure.pi (fun i : Fin 0=>P i.val))).map Prod.fst=η
    rw [Measure.pi_of_empty,Measure.prod_dirac]
    let f : H→H×((i:Fin 0)→T i.val) := fun x=>(x,isEmptyElim)
    change (η.map f).map Prod.fst=η
    have hf : Measurable f := measurable_id.prodMk measurable_const
    rw [Measure.map_map measurable_fst hf]
    exact Measure.map_id
  | succ n ih =>
    let D := fun q : H×((i:Fin (n+1))→T i.val)=>((q.1,fun j : Fin n=>q.2 j.castSucc),q.2 (Fin.last n))
    have hD : Measurable D := by
      exact (measurable_fst.prodMk (measurable_pi_iff.mpr
        (fun i=>(measurable_pi_apply i.castSucc).comp measurable_snd))).prodMk
          ((measurable_pi_apply (Fin.last n)).comp measurable_snd)
    have hg := group_measurable (H:=H) (T:=T) n
    change (η.prod (Measure.pi (fun i : Fin (n+1)=>P i.val))).map
      (Prod.map (group n) id ∘ D)=_
    rw [←Measure.map_map (hg.prodMap measurable_id) hD,last_split η P n,
      ←Measure.map_prod_map _ _ hg measurable_id,Measure.map_id,ih]
    rfl
end
end ColdStartV13.VisitGaussianPhysicalTapeGroup
#print axioms ColdStartV13.VisitGaussianPhysicalTapeGroup.group_law
