import ColdStartV13.VisitGaussianPhysicalAxisJets
import ColdStartV13.ClockInverseAllocation
namespace ColdStartV13.VisitGaussianInverseSlots
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockProductRows ColdStartV13.ClockInverseAllocation ColdStartV13.ClockMatrixInverse ColdStartV13.ClockMatrixEndpoint
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStars
open ColdStartV13.ImplicitRowTensorSums
open private ColdStartV13.ClockAllSlotMatrixProduct.product_tensor ColdStartV13.ClockAllSlotMatrixProduct.transpose_tensor from ColdStartV13.ClockAllSlotMatrixProduct
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι

omit [Fintype ι] [DecidableEq ι] in
/-- Every actual labelled Leibniz allocation is a literal permutation of the underlying
slots, not merely an arbitrary bijection between joint label spaces (which would fail
to preserve all splits). -/
theorem allocation_slots {n:ℕ} (p:Allocation ι n) (hp:p∈allocations n):
    ∃ e:(Fin p.left⊕Fin p.right)≃Fin n,∀ d:Fin n→ι,p.split d=(d ∘ e ∘ Sum.inl,d ∘ e ∘ Sum.inr):=by
  induction n with
  | zero=>
    have h:p=emptyAllocation:=by simpa [allocations] using hp
    subst p
    refine ⟨(Equiv.sumEmpty (Fin 0) (Fin 0)),fun d=>?_⟩
    apply Prod.ext <;> funext k <;> exact Fin.elim0 k
  | succ n ih=>
    simp only [allocations,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
    · obtain ⟨e,he⟩:=ih q hq
      let f:Fin (q.left+1)⊕Fin q.right→Fin (n+1):=Sum.elim (Fin.cases 0 (fun l=>(e (.inl l)).succ)) (fun r=>(e (.inr r)).succ)
      have hsur:Function.Surjective f:=by
        intro k;refine Fin.cases ⟨.inl 0,rfl⟩ (fun k=>?_) k
        rcases e.surjective k with ⟨l|r,rfl⟩
        · exact ⟨.inl l.succ,rfl⟩
        · exact ⟨.inr r,rfl⟩
      have hc:Fintype.card (Fin (q.left+1)⊕Fin q.right)=Fintype.card (Fin (n+1)):=by
        simp only [Fintype.card_sum,Fintype.card_fin];have:=q.length_eq;omega
      refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsur,hc⟩),fun d=>?_⟩
      change (Fin.cons (α:=fun _:Fin (q.left+1)=>ι) (d 0) ((q.split (Fin.tail d)).1),(q.split (Fin.tail d)).2)=_
      rw [he];apply Prod.ext
      · funext k;refine Fin.cases rfl (fun _=>rfl) k
      · rfl
    · obtain ⟨e,he⟩:=ih q hq
      let f:Fin q.left⊕Fin (q.right+1)→Fin (n+1):=Sum.elim (fun l=>(e (.inl l)).succ) (Fin.cases 0 (fun r=>(e (.inr r)).succ))
      have hsur:Function.Surjective f:=by
        intro k;refine Fin.cases ⟨.inr 0,rfl⟩ (fun k=>?_) k
        rcases e.surjective k with ⟨l|r,rfl⟩
        · exact ⟨.inl l,rfl⟩
        · exact ⟨.inr r.succ,rfl⟩
      have hc:Fintype.card (Fin q.left⊕Fin (q.right+1))=Fintype.card (Fin (n+1)):=by
        simp only [Fintype.card_sum,Fintype.card_fin];have:=q.length_eq;omega
      refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsur,hc⟩),fun d=>?_⟩
      change ((q.split (Fin.tail d)).1,Fin.cons (α:=fun _:Fin (q.right+1)=>ι) (d 0) ((q.split (Fin.tail d)).2))=_
      rw [he];apply Prod.ext
      · rfl
      · funext k;refine Fin.cases rfl (fun _=>rfl) k

def Split {D:Type} [Fintype D] (M:(D→ι)→ι→ι→ℝ) (c:ℝ):Prop:=allSplits (matrixTensor M) c
omit [DecidableEq ι] in
theorem split_product {D F:Type} [Fintype D] [Fintype F] {M:(D→ι)→ι→ι→ℝ} {N:(F→ι)→ι→ι→ℝ}
    {p q:ℝ} (hp:0≤p) (hq:0≤q) (hM:Split M p) (hN:Split N q):
    Split (product M N) (p*q):=by
  have hN':allSplits (matrixTensor (ClockAllSlotMatrixProduct.transpose N)) q:=by
    rw [ColdStartV13.ClockAllSlotMatrixProduct.transpose_tensor];exact allSplits_rename _ hN
  change allSplits (matrixTensor (product M N)) _
  rw [ColdStartV13.ClockAllSlotMatrixProduct.product_tensor]
  exact allSplits_rename _ (allSplits_tensorJoin hp hq hM hN')

omit [DecidableEq ι] in
theorem split_relabel {D F:Type} [Fintype D] [Fintype F] (e:D≃F) {M:(D→ι)→ι→ι→ℝ} {p:ℝ}
    (h:Split M p):Split (reindex e M) p:=by
  unfold Split;rw [matrixTensor_reindex];exact allSplits_rename _ h

theorem term_bound (ρ:ℝ) (x:E) (A B:Mat ι) {n:ℕ} (p:Allocation ι n) (hp:p∈allocations n) {a b:ℝ}
    (ha:0≤a) (hb:0≤b) (hA:Split (jetMatrix ρ x A p.left) a) (hB:Split (jetMatrix ρ x B p.right) b):
    Split (matTerm ρ x A B p) (a*b):=by
  obtain ⟨e,he⟩:=allocation_slots p hp
  have H:=split_relabel e (split_product ha hb hA hB)
  have M:matTerm ρ x A B p=reindex e (product (jetMatrix ρ x A p.left) (jetMatrix ρ x B p.right)):=by
    rw [matTerm_eq]
    funext d i j
    simp only [he]
    rfl
  exact M ▸ H

end
end ColdStartV13.VisitGaussianInverseSlots
#print axioms ColdStartV13.VisitGaussianInverseSlots.allocation_slots
#print axioms ColdStartV13.VisitGaussianInverseSlots.term_bound
