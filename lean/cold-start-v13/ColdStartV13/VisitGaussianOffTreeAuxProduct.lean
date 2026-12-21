import ColdStartV13.VisitGaussianOffTreeNativeCylinder

namespace ColdStartV13.VisitGaussianOffTreeAuxProduct
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitGaussianOffTreeNativeCylinder
open MeasureTheory ProbabilityTheory WithLp
noncomputable section

/-- Separate one native singleton from a dependent block product. -/
private theorem option_preserving {I : Type*} [Fintype I] {X : Option I→Type*}
    [∀ j,MeasurableSpace (X j)] (P : (j:Option I)→Measure (X j)) [∀j,SigmaFinite (P j)] :
    MeasurePreserving (MeasurableEquiv.piOptionEquivProd X) (Measure.pi P)
      ((Measure.pi (fun j=>P (some j))).prod (P none)) := by
  let e := MeasurableEquiv.piOptionEquivProd X
  have H : MeasurePreserving e.symm ((Measure.pi (fun j=>P (some j))).prod (P none))
      (Measure.pi P) := ⟨e.symm.measurable,Measure.pi_map_piOptionEquivProd P⟩
  exact H.symm

/-- Two separate singleton addresses precede the two native child
families. Left kinds are references, then N, then G. Right kinds
are outputs. -/
abbrev Kind (I J : Type*) := Option (Option I) ⊕ J

def Label {I J : Type*} (KR : I→Type) (KO : J→Type) : Kind I J→Type
  | .inl (.some (.some i)) => KR i
  | .inl (.some .none) => Unit
  | .inl .none => Unit
  | .inr i => KO i

instance {I J : Type*} (KR : I→Type) (KO : J→Type)
    [∀ i,Fintype (KR i)] [∀ i,Fintype (KO i)] (j : Kind I J) :
    Fintype (Label KR KO j) := by
  cases j with
  | inr i => exact inferInstanceAs (Fintype (KO i))
  | inl i =>
    cases i with
    | none => exact inferInstanceAs (Fintype Unit)
    | some i =>
      cases i with
      | none => exact inferInstanceAs (Fintype Unit)
      | some j => exact inferInstanceAs (Fintype (KR j))

set_option maxHeartbeats 300000 in
/-- Explicitly regroup one native joint coordinate law into the
reference-subtree tape product, the actual innovation N, the unchanged
auxiliary G, and the output subtree tape product. No independent draws
are introduced by the regrouping. -/
theorem physical {p d : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    {KR : I→Type} {KO : J→Type} [∀i,Fintype (KR i)] [∀i,Fintype (KO i)]
    (t : ℕ) (request : (j:Kind I J)→Label KR KO j→List (VisitController.Edge p)×VisitController.NoiseRole)
    (inj : Function.Injective (fun x : Σ j : Kind I J,Label KR KO j=>request x.1 x.2)) :
    let E := EuclideanSpace ℝ (Fin d)
    let γ := stdGaussian E
    let PR := Measure.pi (fun i:I=>Measure.pi (fun _ : KR i=>γ))
    let PO := Measure.pi (fun j:J=>Measure.pi (fun _ : KO j=>γ))
    let read := fun (ω : Realization d) j i=>
      (toLp 2 ((source ω).step p t |>.fresh (request j i).1 (request j i).2) : E)
    HasLaw (fun ω=>
      ((((fun j i=>read ω (.inl (some (some j))) i),read ω (.inl (some none)) ()),
           read ω (.inl none) ()),
          (fun j i=>read ω (.inr j) i))) (((PR.prod γ).prod γ).prod PO) (baseMeasure d) := by
  intro E γ PR PO read
  let P := fun j : Kind I J=>Measure.pi (fun _ : Label KR KO j=>γ)
  let L := fun j : Option (Option I)=>P (.inl j)
  let R := fun j : J=>P (.inr j)
  let F := fun j : Kind I J=>Label KR KO j→E
  let fstSplit := MeasurableEquiv.sumPiEquivProdPi F
  let gSplit := MeasurableEquiv.piOptionEquivProd (fun j : Option (Option I)=>Label KR KO (.inl j)→E)
  let nSplit := MeasurableEquiv.piOptionEquivProd (fun j : Option I=>Label KR KO (.inl (some j))→E)
  let one := MeasurableEquiv.funUnique Unit E
  have HS : MeasurePreserving fstSplit (Measure.pi P) ((Measure.pi L).prod (Measure.pi R)) :=
    measurePreserving_sumPiEquivProdPi P
  have HG : MeasurePreserving gSplit (Measure.pi L)
      ((Measure.pi (fun j=>L (some j))).prod (L none)) := option_preserving L
  have HN : MeasurePreserving nSplit (Measure.pi (fun j=>L (some j)))
      (PR.prod (L (some none))) := option_preserving (fun j=>L (some j))
  have H₁ : MeasurePreserving one (Measure.pi (fun _ : Unit=>γ)) γ :=
    measurePreserving_funUnique γ Unit
  have HMid := (HN.prod H₁).comp HG
  have HL := (((MeasurePreserving.id PR).prod H₁).prod (MeasurePreserving.id γ)).comp HMid
  have HF := (HL.prod (MeasurePreserving.id (Measure.pi R))).comp HS
  have hNative := VisitGaussianOffTreeNativeCylinder.physical (d := d) t request inj
  have hFin := HF.hasLaw.comp hNative
  exact hFin
end
end ColdStartV13.VisitGaussianOffTreeAuxProduct
#print axioms ColdStartV13.VisitGaussianOffTreeAuxProduct.physical
