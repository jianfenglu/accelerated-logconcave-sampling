import ColdStartV13.VisitGaussianPhysicalOutput
namespace ColdStartV13.VisitGaussianTensorSplits
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStars ColdStartV13.CumulantMajorant
open ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianMultiplier ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianOperatorAlgebra ColdStartV13.VisitGaussianPhysicalOutput
open private ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq from ColdStartV13.ImplicitRowTensorSlots
open private ColdStartV13.VisitGaussianSplitRule.append_sd from ColdStartV13.VisitGaussianSplitRule
open scoped ContDiff
noncomputable section
variable {ι D L R:Type} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
local notation "E"=>V ι
abbrev Field (D ι:Type) [Fintype ι]:= (D→ι)→V ι→ℝ
def bank (ρ:ℝ) (T:Field D ι) (n:ℕ):Field (Fin n⊕D) ι:=fun w=>
  scaledDerivatives ρ (List.ofFn (w∘Sum.inl)) (T (w∘Sum.inr))
def cut (e:D≃R⊕L) (T:Field D ι) (u:L→ι) (v:R→ι):E→ℝ:=T ((Sum.elim v u)∘e)
private def pos {L R:Type}:R≃Subtype (Sum.elim (fun _:R=>True) (fun _:L=>False)) where
  toFun r:=⟨.inl r,trivial⟩
  invFun t:=match t with | ⟨.inl r,_⟩=>r | ⟨.inr _,h⟩=>False.elim h
  left_inv _:=rfl
  right_inv t:=by rcases t with ⟨(r|l),h⟩;rfl;exact False.elim h
private def neg {L R:Type}:L≃{t:R⊕L//¬Sum.elim (fun _:R=>True) (fun _:L=>False) t} where
  toFun l:=⟨.inr l,id⟩
  invFun t:=match t with | ⟨.inr l,_⟩=>l | ⟨.inl _,h⟩=>False.elim (h trivial)
  left_inv _:=rfl
  right_inv t:=by rcases t with ⟨(r|l),h⟩;exact False.elim (h trivial);rfl

omit [Fintype D] [DecidableEq ι] in
theorem split_canonical [Nonempty R] [Nonempty L] (T:Tensor (R⊕L) ι) {C:ℝ} (H:allSplits T C):
    splitBound (fun (v:R→ι) (u:L→ι)=>T (Sum.elim v u)) C:=by
  classical
  let P:R⊕L→Prop:=Sum.elim (fun _=>True) (fun _=>False)
  have G:splitBound (flatten T P) C:=
    (ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq (Fintype.ofFinite _) inferInstance (Fintype.ofFinite _) inferInstance _ _).mp
    (H P ⟨.inl (Classical.arbitrary R),trivial⟩ ⟨.inr (Classical.arbitrary L),id⟩)
  have Q:=splitBound_reindex G (pos (R:=R) (L:=L) |>.arrowCongr (Equiv.refl ι)) (neg (L:=L) (R:=R) |>.arrowCongr (Equiv.refl ι))
  convert Q using 1
  funext v u
  apply congrArg T;funext i
  cases i <;> simp [P,pos,neg]

/-- A nontrivial split is retained even when the derivative Gaussian labels are
adjoined solely to its output. The quadratic bound involves no dimension or count of labels. -/
theorem bank_cut [Nonempty R] [Nonempty L] (ρ:ℝ) (T:Field D ι) (e:D≃R⊕L)
    (n:ℕ) (w:E) {C:ℝ} (hC:0≤C) (H:allSplits (fun k=>bank ρ T n k w) C):
    KernelBound ρ (cut e T) n w C:=by
  classical
  let order:(Fin n⊕D)≃(Fin n⊕R)⊕L:=(Equiv.sumCongr (Equiv.refl _) e).trans (Equiv.sumAssoc _ _ _).symm
  have h:=split_canonical _ (allSplits_rename order H)
  have h':=splitBound_reindex h (Equiv.sumArrowEquivProdArrow (Fin n) R ι).symm (Equiv.refl _)
  intro m
  have hE:=energyBound_of_splitBound hC h' m
  have hh (u:Fin n→ι) (v:R→ι) (m:L→ι) (d:D):Sum.elim (Sum.elim u v) m ((Equiv.sumAssoc (Fin n) R L).symm (.inr (e d)))=Sum.elim v m (e d):=by cases e d <;> rfl
  simpa [hh,energy,action,Fintype.sum_prod_type,rename,order,bank,cut,Function.comp_def,Equiv.sumArrowEquivProdArrow] using hE

def merge (p j:ℕ) (D:Type):(Fin (p+j)⊕D)≃Fin p⊕(Fin j⊕D):=
  (Equiv.sumCongr (finSumFinEquiv (m:=p) (n:=j)).symm (Equiv.refl D)).trans (Equiv.sumAssoc _ _ _)

omit [Fintype D] in
theorem nested (ρ:ℝ) (T:Field D ι) (p j:ℕ) (w:E):
    (fun a=>bank ρ (bank ρ T j) p a w)=rename (merge p j D) (fun a=>bank ρ T (p+j) a w):=by
  funext a
  let u:Fin p→ι:=fun i=>a (.inl i)
  let v:Fin j→ι:=fun i=>a (.inr (.inl i))
  let f:=T (fun i=>a (.inr (.inr i)))
  change scaledDerivatives ρ (List.ofFn u) (scaledDerivatives ρ (List.ofFn v) f) w=_
  rw [←ColdStartV13.VisitGaussianSplitRule.append_sd,←List.ofFn_fin_append]
  unfold rename bank
  congr 2
  funext x
  refine Fin.addCases (fun i=>?_) (fun i=>?_) x <;> simp [merge,u,v,finSumFinEquiv]

/-- Strict deterministic all-split banks for the original field give actual
random-test estimates for each arbitrarily split mixed spatial derivative.
The p extra Sobolev derivatives spend no factorial in j and no dimension. -/
theorem jet_operator [Nonempty R] [Nonempty L] {ρ C B Λ:ℝ} (hC:0<C) (hB:0<B) (hΛ:0<Λ)
    (T:Field D ι) (hT:∀ a,Good (T a)) (j s:ℕ) (e:(Fin j⊕D)≃R⊕L)
    (hS:2*(s:ℝ)*B≤Λ)
    (H:∀ p≤s,∀ w,allSplits (fun a=>bank ρ T (p+j) a w) (C*B^p)):
    Operator ρ Λ s 0 (2*C) (cut e (bank ρ T j)):=by
  apply base hC hB hΛ _ (fun i k=>(hT _).scaleDer ρ _) s hS
  intro p hp w
  apply bank_cut ρ (bank ρ T j) e p w (by positivity)
  rw [nested];exact allSplits_rename _ (H p hp w)
end
end ColdStartV13.VisitGaussianTensorSplits
#print axioms ColdStartV13.VisitGaussianTensorSplits.bank_cut
#print axioms ColdStartV13.VisitGaussianTensorSplits.jet_operator
