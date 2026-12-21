import ColdStartV13.VisitGaussianOffTreeFreshHistory
import Mathlib.MeasureTheory.Constructions.Pi

namespace ColdStartV13.VisitGaussianPhysicalFiniteMarks
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitGaussianOffTreeFreshHistory (retain)
noncomputable section
universe u v
variable {H : Type u} {E : Type v} [MeasurableSpace H] [MeasurableSpace E]

/-- A chronological prefix is retained in full. A new mark goes in its
actual last position, not at a newly sampled or permuted coordinate. -/
def appendMark (n : ℕ) (q : (H×(Fin n→E))×E) : H×(Fin (n+1)→E) :=
  (q.1.1,(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>E) (Fin.last n)).symm
    (q.2,q.1.2))

omit [MeasurableSpace H] in
theorem appendMark_coordinates (n : ℕ) (q : (H×(Fin n→E))×E) :
    (appendMark n q).1=q.1.1 ∧
    (appendMark n q).2 (Fin.last n)=q.2 ∧
    ∀ j : Fin n,(appendMark n q).2 j.castSucc=q.1.2 j := by
  simp only [appendMark,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Equiv.coe_fn_mk,Fin.insertNth_last',Fin.snoc_last,Fin.snoc_castSucc]
  exact ⟨trivial,trivial,fun _=>trivial⟩

theorem appendMark_measurable (n : ℕ) :
    Measurable (appendMark (H:=H) (E:=E) n) := by
  exact (measurable_fst.comp measurable_fst).prodMk
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>E) (Fin.last n)).symm.measurable.comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

theorem appendMark_product (η : Measure H) (γ : Measure E)
    [IsProbabilityMeasure η] [IsProbabilityMeasure γ] (n : ℕ) :
    ((η.prod (Measure.pi (fun _ : Fin n=>γ))).prod γ).map
      (appendMark (H:=H) (E:=E) n)=η.prod (Measure.pi (fun _ : Fin (n+1)=>γ)) := by
  let A : Measure (Fin n→E) := Measure.pi (fun _ : Fin n=>γ)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>E) (Fin.last n)
  let f : (H×(Fin n→E))×E ≃ᵐ H×((Fin n→E)×E) := MeasurableEquiv.prodAssoc
  have hswap : (A.prod γ).map Prod.swap=γ.prod A := Measure.prod_swap
  have he : (γ.prod A).map e.symm=Measure.pi (fun _ : Fin (n+1)=>γ) :=
    (MeasurePreserving.symm e
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>γ) (Fin.last n))).map_eq
  have hf : ((η.prod A).prod γ).map f = η.prod (A.prod γ) :=
    (measurePreserving_prodAssoc η A γ).map_eq
  have hs : Measurable (e.symm ∘ (Prod.swap : (Fin n→E)×E→E×(Fin n→E))) :=
    e.symm.measurable.comp measurable_swap
  change (((η.prod A).prod γ).map
    (Prod.map id (e.symm ∘ Prod.swap) ∘ f))=_
  rw [←Measure.map_map (measurable_id.prodMap hs) f.measurable,hf,
    ←Measure.map_prod_map _ _ measurable_id hs,Measure.map_id,
    ←Measure.map_map e.symm.measurable measurable_swap,hswap,he]

section Recursion
variable (η : Measure H) [IsProbabilityMeasure η]
variable {T : ℕ→Type u} [∀ j,MeasurableSpace (T j)]
variable (P : (j:ℕ)→Measure (T j)) [∀j,IsProbabilityMeasure (P j)]

/-- Source history with the first n same private packets. The measure
is the original disjoint finite cylinder, grouped in reveal order. -/
def Tape (H : Type u) (T : ℕ→Type u) : ℕ→Type u
  | 0 => H
  | n+1 => Tape H T n × T n

instance tapeMeasurable (n : ℕ) : MeasurableSpace (Tape H T n) :=
  match n with
  | 0 => ‹MeasurableSpace H›
  | n+1 => @Prod.instMeasurableSpace _ _ (tapeMeasurable n) (inferInstance : MeasurableSpace (T n))

def tapeMeasure (n : ℕ) : Measure (Tape H T n) :=
  match n with
  | 0 => η
  | n+1 => (tapeMeasure n).prod (P n)

instance tapeProbability (n : ℕ) : IsProbabilityMeasure (tapeMeasure η P n) := by
  induction n with
  | zero => exact ‹IsProbabilityMeasure η›
  | succ n ih =>
    change IsProbabilityMeasure ((tapeMeasure η P n).prod (P n))
    let : IsProbabilityMeasure (tapeMeasure η P n) := ih
    infer_instance

/-- The history argument contains precisely the initial revealed cache
and the earlier emitted W marks, and no current or future packet. -/
def replay (m : (j:ℕ)→(H×(Fin j→E))×T j→E) :
    (n:ℕ)→Tape H T n→H×(Fin n→E)
  | 0,h => (h,isEmptyElim)
  | n+1,z =>
    let a := replay m n z.1
    appendMark n (a,m n (a,z.2))

theorem replay_measurable (m : (j:ℕ)→(H×(Fin j→E))×T j→E)
    (hm : ∀j,Measurable (m j)) (n : ℕ) : Measurable (replay m n) := by
  induction n with
  | zero => exact measurable_id.prodMk measurable_const
  | succ n ih =>
    let a := ih.comp (measurable_fst :
      Measurable (Prod.fst : Tape H T (n+1)→Tape H T n))
    exact (appendMark_measurable n).comp (a.prodMk ((hm n).comp (a.prodMk measurable_snd)))

/-- Finite conditional independence with the same initial history
retained after every actual parent-first visit. In particular this
does not generate replacement samples for a cached G. -/
theorem replay_product (γ : Measure E) [IsProbabilityMeasure γ]
    (m : (j:ℕ)→(H×(Fin j→E))×T j→E)
    (hm : ∀j,Measurable (m j))
    (hLaw : ∀j h,(P j).map (fun y=>m j (h,y))=γ) (n : ℕ) :
    (tapeMeasure η P n).map (replay m n)=η.prod (Measure.pi (fun _ : Fin n=>γ)) := by
  induction n with
  | zero =>
    change η.map (fun h=>(h,(isEmptyElim : Fin 0→E)))=_
    rw [Measure.pi_of_empty, Measure.prod_dirac]
  | succ n ih =>
    let A := Measure.pi (fun _ : Fin n=>γ)
    let a := replay m n
    let f := fun q : (H×(Fin n→E))×T n=>(q.1,m n q)
    have ha : Measurable a := replay_measurable m hm n
    have hf : Measurable f := measurable_fst.prodMk (hm n)
    change ((tapeMeasure η P n).prod (P n)).map
      (appendMark n ∘ f ∘ Prod.map a id)=_
    rw [←Measure.map_map (appendMark_measurable n) (hf.comp (ha.prodMap measurable_id)),
      ←Measure.map_map hf (ha.prodMap measurable_id),
      ←Measure.map_prod_map _ _ ha measurable_id,Measure.map_id,ih]
    change (((η.prod A).prod (P n)).map f).map (appendMark n)=_
    rw [retain (η.prod A) (P n) γ (m n) (hm n) (hLaw n)]
    exact appendMark_product η γ n

end Recursion
end
end ColdStartV13.VisitGaussianPhysicalFiniteMarks
#print axioms ColdStartV13.VisitGaussianPhysicalFiniteMarks.appendMark_product
#print axioms ColdStartV13.VisitGaussianPhysicalFiniteMarks.replay_product
