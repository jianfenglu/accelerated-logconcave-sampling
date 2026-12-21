import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitTerminalAllLayers
import ColdStartV13.VisitStackThirdCalculus

/-! Finite descendants-first price calculus for the actual full Book.
Only the earlier-centre restrictions used by each layer are needed. -/
namespace ColdStartV13.V0808GainEndpointLayerPrice
open ColdStartV13.VisitTerminalAllLayers
open ColdStartV13.VisitStackThirdCalculus (PricedThird)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ContinuousLinearMap
open scoped ContDiff BigOperators
noncomputable section
variable {I A S B Z : Type*} [Fintype I]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem sum_third (s : Finset I) (f : I→A→(I→B)) (hf : ∀i,PricedThird (f i)) :
    PricedThird (∑ i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact PricedThird.linear (0 : A→L[ℝ](I→B))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i).add ih

private theorem sum_price (s : Finset I) (f : I→A→(I→B)) (hf : ∀i,Priced (f i)) :
    Priced (∑ i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Priced.linear (0 : A→L[ℝ](I→B))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i).add ih

theorem pi_third (f : I→A→B) (hf : ∀i,PricedThird (f i)) :
    PricedThird (fun a i=>f i a) := by
  classical
  let E := fun i=>ContinuousLinearMap.single ℝ (fun _ : I=>B) i
  let F := fun i=>E i ∘ f i
  have h : PricedThird (∑ i,F i) :=
    sum_third Finset.univ F (fun i=>(PricedThird.linear (E i)).comp (hf i))
  have hEq : (∑ i,F i)=(fun a i=>f i a) := by
    funext a
    rw [Finset.sum_apply]
    change (∑ i : I,(Pi.single i (f i a) : I→B))=(fun j : I=>f j a)
    exact LinearMap.sum_single_apply (fun _ : I=>B) (fun j : I=>f j a)
  exact hEq ▸ h

theorem pi_price (f : I→A→B) (hf : ∀i,Priced (f i)) :
    Priced (fun a i=>f i a) := by
  classical
  let E := fun i=>ContinuousLinearMap.single ℝ (fun _ : I=>B) i
  let F := fun i=>E i ∘ f i
  have h : Priced (∑ i,F i) :=
    sum_price Finset.univ F (fun i=>(Priced.linear (E i)).comp (hf i))
  have hEq : (∑ i,F i)=(fun a i=>f i a) := by
    funext a
    rw [Finset.sum_apply]
    change (∑ i : I,(Pi.single i (f i a) : I→B))=(fun j : I=>f j a)
    exact LinearMap.sum_single_apply (fun _ : I=>B) (fun j : I=>f j a)
  exact hEq ▸ h

local notation "T" => Bank S I B

theorem layer (lvl : I→ℕ) (c : I→T→Z) (f : I→Z→B≃B) (k : ℕ)
    (hC : ∀i,lvl i=k→PricedThird (fun x=>c i (earlier lvl k x)))
    (hF : ∀i,PricedThird (fun z : Z×B=>f i z.1 z.2))
    (hI : ∀i,Priced (fun z : Z×B=>(f i z.1).symm z.2)) :
    PricedThird (VisitTerminalAllLayers.layer lvl c f k) ∧
      Priced (VisitTerminalAllLayers.layer lvl c f k).symm := by
  let Q := fun i=>(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I=>B) i).comp
    (ContinuousLinearMap.snd ℝ S (I→B))
  have hQ (i : I) : PricedThird (fun x : T=>x.2 i) := by
    have heq : ((Q i : T→L[ℝ]B) : T→B)=(fun x : T=>x.2 i) := by
      funext x
      rfl
    rw [←heq]
    exact PricedThird.linear (Q i)
  have ha (i : I) : PricedThird (fun x : T=>if lvl i=k then f i (c i (earlier lvl k x)) (x.2 i) else x.2 i) := by
    by_cases hi : lvl i=k
    · simp only [hi,ite_true]
      exact (hF i).comp ((hC i hi).pair (hQ i))
    · simpa only [hi,ite_false] using hQ i
  have hb (i : I) : Priced (fun x : T=>if lvl i=k then (f i (c i (earlier lvl k x))).symm (x.2 i) else x.2 i) := by
    by_cases hi : lvl i=k
    · simp only [hi,ite_true]
      exact (hI i).comp ((hC i hi).price.pair (hQ i).price)
    · simpa only [hi,ite_false] using (hQ i).price
  exact ⟨(PricedThird.linear (ContinuousLinearMap.fst ℝ S (I→B))).pair (pi_third _ ha),
    (Priced.linear (ContinuousLinearMap.fst ℝ S (I→B))).pair (pi_price _ hb)⟩

theorem full (lvl : I→ℕ) (c : I→T→Z) (f : I→Z→B≃B) (k : ℕ)
    (hC : ∀i,PricedThird (fun x=>c i (earlier lvl (lvl i) x)))
    (hF : ∀i,PricedThird (fun z : Z×B=>f i z.1 z.2))
    (hI : ∀i,Priced (fun z : Z×B=>(f i z.1).symm z.2)) :
    PricedThird (VisitTerminalAllLayers.full lvl c f k) ∧
      Priced (VisitTerminalAllLayers.full lvl c f k).symm := by
  induction k with
  | zero =>
    exact ⟨PricedThird.linear (ContinuousLinearMap.id ℝ T),
      Priced.linear (ContinuousLinearMap.id ℝ T)⟩
  | succ k ih =>
    have h := layer lvl c f k (fun i hi=>by simpa only [hi] using hC i) hF hI
    exact ⟨ih.1.comp h.1,h.2.comp ih.2⟩

end
end ColdStartV13.V0808GainEndpointLayerPrice

#assert_standard_axioms ColdStartV13.V0808GainEndpointLayerPrice.full
