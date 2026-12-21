import ColdStartV13.V13SignedAngularAxisPrefixBundle
import ColdStartV13.VisitGaussianPhysicalLeaves
import ColdStartV13.VisitGaussianInverseBound
import ColdStartV13.VisitGaussianInverseSlots
import ColdStartV13.V13SignedAngularMatrixJetJoin
import ColdStartV13.V13SignedAngularWeightedProduct
import ColdStartV13.VisitGaussianCarriedOperator
import ColdStartV13.VisitGaussianOperatorAlgebra
import ColdStartV13.VisitGaussianFactorialBudget

noncomputable section
local instance (priority := low) auxChoiceDecEq (A:Type) : DecidableEq A := Classical.typeDecidableEq A


section
-- module fragment JoinLayout
open Set Finset
open ColdStartV13.GaussianSobolev ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianCarriedOperator ColdStartV13.VisitGaussianOperator
open ColdStartV13.SignedAngularIndependentJoin
namespace ColdStartV13.SignedAngularJoinLayout
noncomputable section
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K]
local notation "E"=>V ι
abbrev Field (S C X:Type):=(S→C)→X→ℝ

def stitched {A B:Type} (U:Field (A⊕PUnit.{1}) K E) (V:Field (B⊕PUnit.{1}) K E):
    Field (A⊕B) K E:=
  fun w z=>∑k:K,U (Sum.elim (w ∘ Sum.inl) (fun _=>k)) z*V (Sum.elim (w ∘ Sum.inr) (fun _=>k)) z

def layout {S R L:Type} (e:S≃R⊕L) (T:Field S K E) (v:L→K) (w:R→K):E→ℝ:=
  T (Sum.elim w v ∘ e)

def AllCuts {S:Type} (ρ Λ:ℝ) (s m:ℕ) (C:ℝ) (T:Field S K E):Prop:=
  ∀ (L R:Type) [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [Nonempty L] [Nonempty R]
    (e:S≃R⊕L),Complete ρ Λ s m C (layout e T)

set_option maxHeartbeats 600000 in
theorem complete_relabel {A B A' B':Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    {ρ Λ C:ℝ} {s m:ℕ} {T:A→B→E→ℝ} (e:A'≃A) (d:B'≃B)
    (H:Complete ρ Λ s m C T):
    Complete ρ Λ s m C (reindex e d T):=by
  intro τ _ _
  let e₀:=Equiv.prodCongr e (Equiv.refl τ)
  let d₀:=Equiv.prodCongr d (Equiv.refl τ)
  have he:reindex e₀ d₀ (lift τ T)=lift τ (reindex e d T):=rfl
  change Operator ρ Λ s m C (lift τ (reindex e d T))
  rw [←he]
  exact reindex_operator e₀ d₀ (H τ)

def layoutJoin {L₁ R₁ L₂ R₂:Type} :
    (R₁⊕L₁)⊕(R₂⊕L₂)≃(R₁⊕R₂)⊕(L₁⊕L₂) where
  toFun
    | .inl (.inl a)=>.inl (.inl a)
    | .inl (.inr a)=>.inr (.inl a)
    | .inr (.inl a)=>.inl (.inr a)
    | .inr (.inr a)=>.inr (.inr a)
  invFun
    | .inl (.inl a)=>.inl (.inl a)
    | .inl (.inr a)=>.inr (.inl a)
    | .inr (.inl a)=>.inl (.inr a)
    | .inr (.inr a)=>.inr (.inr a)
  left_inv := fun x=>by rcases x with (⟨a|a⟩|⟨a|a⟩) <;> rfl
  right_inv := fun x=>by rcases x with (⟨a|a⟩|⟨a|a⟩) <;> rfl

def leftPorts {A L R:Type} (e:A≃R⊕L) : (A⊕PUnit.{1})≃ R⊕(L⊕PUnit.{1}):=
  (Equiv.sumCongr e (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)

def placeRight (L R:Type) : (R⊕L)⊕PUnit.{1}≃ (R⊕PUnit.{1})⊕L where
  toFun
    | .inl (.inl x)=>.inl (.inl x)
    | .inl (.inr x)=>.inr x
    | .inr x=>.inl (.inr x)
  invFun
    | .inl (.inl x)=>.inl (.inl x)
    | .inl (.inr x)=>.inr x
    | .inr x=>.inl (.inr x)
  left_inv := fun x=>by rcases x with (⟨a|a⟩|a) <;> rfl
  right_inv := fun x=>by rcases x with (⟨a|a⟩|a) <;> rfl

def rightPorts {A L R:Type} (e:A≃R⊕L) : (A⊕PUnit.{1})≃ (R⊕PUnit.{1})⊕L:=
  (Equiv.sumCongr e (Equiv.refl _)).trans (placeRight L R)

def labelProd (A B K:Type):(A→K)×(B→K)≃(A⊕B→K):=(Equiv.sumArrowEquivProdArrow A B K).symm

def edgeProd (A K:Type):(A→K)×K≃(A⊕PUnit.{1}→K):=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.punitArrowEquiv K).symm).trans (labelProd A PUnit.{1} K)

set_option maxHeartbeats 700000 in
theorem cut_join {A B L₁ R₁ L₂ R₂:Type} [Fintype L₁] [Fintype R₁] [Fintype L₂] [Fintype R₂]
    [DecidableEq L₁] [DecidableEq R₁] [DecidableEq L₂] [DecidableEq R₂]
    [Nonempty R₁] [Nonempty L₂]
    {ρ Λ a b:ℝ} (s m n:ℕ) (U:Field (A⊕PUnit.{1}) K E) (V:Field (B⊕PUnit.{1}) K E)
    (hV:∀ w,Good (V w))
    (e₁:A≃R₁⊕L₁) (e₂:B≃R₂⊕L₂)
    (hU:AllCuts ρ Λ s m a U) (h:AllCuts ρ Λ (s+m) n b V):
    Complete ρ Λ s (m+n) (a*b)
      (layout ((Equiv.sumCongr e₁ e₂).trans layoutJoin) (stitched U V)):=by
  have : Nonempty (L₁⊕PUnit.{1}):=⟨.inr PUnit.unit⟩
  have : Nonempty (R₂⊕PUnit.{1}):=⟨.inr PUnit.unit⟩
  let P:=reindex (edgeProd L₁ K) (Equiv.refl (R₁→K)) (layout (leftPorts e₁) U)
  let Q:=reindex (Equiv.refl (L₂→K)) (edgeProd R₂ K) (layout (rightPorts e₂) V)
  have hP:Complete ρ Λ s m a P:=complete_relabel _ _ (hU (L₁⊕PUnit.{1}) R₁ (leftPorts e₁))
  have hQ:Complete ρ Λ (s+m) n b Q:=complete_relabel _ _ (h L₂ (R₂⊕PUnit.{1}) (rightPorts e₂))
  have hJ:=complete_join s m n P Q (fun _ _=>hV _) hP hQ
  have H:=complete_relabel (labelProd L₁ L₂ K).symm (labelProd R₁ R₂ K).symm hJ
  convert H using 1
  funext x y z
  unfold layout stitched reindex join P Q
  apply sum_congr rfl
  intro k _
  congr 2
  · funext v
    rcases v with (v|v)
    · cases hh:e₁ v <;> simp [leftPorts,layoutJoin,hh,labelProd,edgeProd,Equiv.sumAssoc]
    · rfl
  · funext v
    rcases v with (v|v)
    · cases hh:e₂ v <;> simp [rightPorts,placeRight,layoutJoin,hh,labelProd,edgeProd]
    · rfl

/-- Every nontrivial exterior split admits an orientation with
nonempty input/output portions on the required two factors. -/
theorem orient {A B:Type} [Nonempty A] [Nonempty B] (p:A→Prop) (q:B→Prop)
    (hpos:(∃a,p a) ∨ (∃b,q b)) (hneg:(∃a,¬p a) ∨ (∃b,¬q b)):
    ((∃a,p a) ∧ (∃b,¬q b)) ∨ ((∃b,q b) ∧ (∃a,¬p a)):=by
  classical
  rcases hpos with hA|hB <;> rcases hneg with hA'|hB'
  · let b:=Classical.choice ‹Nonempty B›
    by_cases hb:q b
    · exact Or.inr ⟨⟨b,hb⟩,hA'⟩
    · exact Or.inl ⟨hA,⟨b,hb⟩⟩
  · exact Or.inl ⟨hA,hB'⟩
  · exact Or.inr ⟨hB,hA'⟩
  · let a:=Classical.choice ‹Nonempty A›
    by_cases ha:p a
    · exact Or.inl ⟨⟨a,ha⟩,hB'⟩
    · exact Or.inr ⟨hB,⟨a,ha⟩⟩

end
end ColdStartV13.SignedAngularJoinLayout
#print axioms ColdStartV13.SignedAngularJoinLayout.cut_join
#print axioms ColdStartV13.SignedAngularJoinLayout.orient
end


section
-- module fragment JoinAllCuts
open Set Finset
open ColdStartV13.GaussianSobolev ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianCarriedOperator ColdStartV13.VisitGaussianOperator
open ColdStartV13.SignedAngularJoinLayout
namespace ColdStartV13.SignedAngularJoinAllCuts
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K]
local notation "E"=>V ι

def splitLeft {S R L:Type} (e:S≃R⊕L) : R≃{x:S // (e x).isLeft} where
  toFun r:=⟨e.symm (.inl r),by simp⟩
  invFun x:=(e x).getLeft x.2
  left_inv _:=by simp
  right_inv x:=Subtype.ext (by simp)

theorem right_isLeft {A B:Type} (x:A⊕B):x.isRight ↔ ¬x.isLeft:=by
  cases x <;> simp

def splitRight {S R L:Type} (e:S≃R⊕L):L≃{x:S // (e x).isRight} where
  toFun l:=⟨e.symm (.inr l),by simp⟩
  invFun x:=(e x).getRight x.2
  left_inv _:=by simp
  right_inv x:=Subtype.ext (by simp)

def sideEquivL {S R L R' L':Type} (e:S≃R⊕L) (e':S≃R'⊕L')
    (h:∀s,(e s).isLeft↔(e' s).isLeft):R≃R':=
  (splitLeft e).trans ((Equiv.subtypeEquivRight h).trans (splitLeft e').symm)

def sideEquivR {S R L R' L':Type} (e:S≃R⊕L) (e':S≃R'⊕L')
    (h:∀s,(e s).isLeft↔(e' s).isLeft):L≃L':=
  (splitRight e).trans ((Equiv.subtypeEquivRight (fun s=>
    (right_isLeft (e s)).trans ((not_congr (h s)).trans (right_isLeft (e' s)).symm))).trans
      (splitRight e').symm)

theorem compatible {S R L R' L':Type} (e:S≃R⊕L) (e':S≃R'⊕L')
    (h:∀s,(e s).isLeft↔(e' s).isLeft):
    e.trans (Equiv.sumCongr (sideEquivL e e' h) (sideEquivR e e' h))=e':=by
  ext s
  rcases h₀:e s with r|l
  · simp only [Equiv.trans_apply,h₀,Equiv.sumCongr_apply,Sum.map_inl]
    have he:e.symm (.inl r)=s:=e.symm_apply_eq.mpr h₀.symm
    let q := (Equiv.subtypeEquivRight h) ((splitLeft e) r)
    have H := congrArg Subtype.val ((splitLeft e').apply_symm_apply q)
    change e'.symm (.inl (sideEquivL e e' h r))=e.symm (.inl r) at H
    have HH := congrArg e' (H.trans he)
    simpa only [Equiv.apply_symm_apply] using HH
  · simp only [Equiv.trans_apply,h₀,Equiv.sumCongr_apply,Sum.map_inr]
    have he:e.symm (.inr l)=s:=e.symm_apply_eq.mpr h₀.symm
    let hR := fun s=>(right_isLeft (e s)).trans ((not_congr (h s)).trans (right_isLeft (e' s)).symm)
    let q := (Equiv.subtypeEquivRight hR) ((splitRight e) l)
    have H := congrArg Subtype.val ((splitRight e').apply_symm_apply q)
    change e'.symm (.inr (sideEquivR e e' h l))=e.symm (.inr l) at H
    have HH := congrArg e' (H.trans he)
    simpa only [Equiv.apply_symm_apply] using HH

theorem same_cut {S R L R' L':Type} [Fintype R] [Fintype L] [Fintype R'] [Fintype L']
    [DecidableEq R] [DecidableEq L] [DecidableEq R'] [DecidableEq L']
    {ρ Λ C:ℝ} {s m:ℕ} (T:Field S K E) (e:S≃R⊕L) (e':S≃R'⊕L')
    (h:∀s,(e s).isLeft↔(e' s).isLeft) (H:Complete ρ Λ s m C (layout e' T)):
    Complete ρ Λ s m C (layout e T):=by
  let dL:=(sideEquivR e e' h).arrowCongr (Equiv.refl K)
  let dR:=(sideEquivL e e' h).arrowCongr (Equiv.refl K)
  have HS:=complete_relabel dL dR H
  have he:reindex dL dR (layout e' T)=layout e T:=by
    funext i j z
    change T (Sum.elim (dR j) (dL i) ∘ e') z=T (Sum.elim j i ∘ e) z
    apply congrArg (fun q:S→K=>T q z)
    funext v
    have hh:=congrArg (fun q:S≃R'⊕L'=>q v) (compatible e e' h)
    change (Equiv.sumCongr (sideEquivL e e' h) (sideEquivR e e' h)) (e v)=e' v at hh
    change Sum.elim (dR j) (dL i) (e' v)=Sum.elim j i (e v)
    rw [←hh]
    cases hv:e v <;> simp [dL,dR,Equiv.arrowCongr]
  exact he ▸ HS

def factorCut {A B R L:Type} (e:A⊕B≃R⊕L) :=
  (Equiv.sumCongr (Equiv.sumCompl (fun a=>(e (.inl a)).isLeft)).symm
      (Equiv.sumCompl (fun b=>(e (.inr b)).isLeft)).symm).trans layoutJoin

theorem factorCut_side {A B R L:Type} (e:A⊕B≃R⊕L) (s:A⊕B):
    (e s).isLeft↔(factorCut e s).isLeft:=by
  cases s with
  | inl a=>
    by_cases h:(e (.inl a)).isLeft
    · simp [factorCut,layoutJoin,h]
    · simp [factorCut,layoutJoin,h]
  | inr b=>
    by_cases h:(e (.inr b)).isLeft
    · simp [factorCut,layoutJoin,h]
    · simp [factorCut,layoutJoin,h]

set_option maxHeartbeats 950000 in
/-- When the left factor has an output and the right factor an input,
transfer the exact oriented product back to the requested labels.
The opposite orientation is obtained by swapping the two factors;
the elementary orient theorem identifies which to use. -/
theorem original_cut {A B R L:Type} [Fintype A] [Fintype B] [Fintype R] [Fintype L] [DecidableEq R] [DecidableEq L]
    {ρ Λ a b:ℝ} (s m n:ℕ) (U:Field (A⊕PUnit.{1}) K E) (V:Field (B⊕PUnit.{1}) K E)
    (hV:∀w,Good (V w)) (e:A⊕B≃R⊕L)
    (h₁:∃ x:A,(e (.inl x)).isLeft) (h₂:∃ y:B,¬(e (.inr y)).isLeft)
    (hU:AllCuts ρ Λ s m a U) (h:AllCuts ρ Λ (s+m) n b V):
    Complete ρ Λ s (m+n) (a*b) (layout e (stitched U V)):=by
  have : Nonempty {x:A // (e (.inl x)).isLeft}:=⟨⟨Classical.choose h₁,Classical.choose_spec h₁⟩⟩
  have : Nonempty {y:B // ¬(e (.inr y)).isLeft}:=⟨⟨Classical.choose h₂,Classical.choose_spec h₂⟩⟩
  have H:=cut_join s m n U V hV (Equiv.sumCompl fun x:A=>(e (.inl x)).isLeft).symm
    (Equiv.sumCompl fun y:B=>(e (.inr y)).isLeft).symm hU h
  exact same_cut (stitched U V) e (factorCut e) (factorCut_side e) H
omit [DecidableEq ι] in
theorem layout_swap {A B R L:Type} (e:A⊕B≃R⊕L)
    (U:Field (A⊕PUnit.{1}) K E) (V:Field (B⊕PUnit.{1}) K E):
    layout ((Equiv.sumComm B A).trans e) (stitched V U)=layout e (stitched U V):=by
  funext i j z
  unfold stitched layout
  apply sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem all_cuts_join {A B:Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {ρ Λ a b:ℝ} (s m n:ℕ) (U:Field (A⊕PUnit.{1}) K E) (V:Field (B⊕PUnit.{1}) K E)
    (hUgood:∀w,Good (U w)) (hVgood:∀w,Good (V w))
    (hU:AllCuts ρ Λ s m a U) (hU':AllCuts ρ Λ (s+n) m a U)
    (hV:AllCuts ρ Λ s n b V) (hV':AllCuts ρ Λ (s+m) n b V):
    AllCuts ρ Λ s (m+n) (a*b) (stitched U V):=by
  intro L R _ _ _ _ _ _ e
  let p:A→Prop:=fun x=>(e (.inl x)).isLeft
  let q:B→Prop:=fun y=>(e (.inr y)).isLeft
  have hp:(∃x,p x) ∨ (∃y,q y):=by
    let r:=Classical.choice ‹Nonempty R›
    let s:=e.symm (.inl r)
    have hs:(e s).isLeft:=by simp [s]
    rcases hs₀:s with x|y
    · exact Or.inl ⟨x,by simpa only [p,hs₀] using hs⟩
    · exact Or.inr ⟨y,by simpa only [q,hs₀] using hs⟩
  have hn:(∃x,¬p x) ∨ (∃y,¬q y):=by
    let l:=Classical.choice ‹Nonempty L›
    let s:=e.symm (.inr l)
    have hs:¬(e s).isLeft:=by simp [s]
    rcases hs₀:s with x|y
    · exact Or.inl ⟨x,by simpa only [p,hs₀] using hs⟩
    · exact Or.inr ⟨y,by simpa only [q,hs₀] using hs⟩
  rcases orient p q hp hn with h|h
  · exact original_cut s m n U V hVgood e h.1 h.2 hU hV'
  · have H:=original_cut s n m V U hUgood ((Equiv.sumComm B A).trans e) h.1 h.2 hV hU'
    rw [layout_swap,add_comm n m,mul_comm b a] at H
    exact H

end
end ColdStartV13.SignedAngularJoinAllCuts
#print axioms ColdStartV13.SignedAngularJoinAllCuts.original_cut
#print axioms ColdStartV13.SignedAngularJoinAllCuts.all_cuts_join
end


section
-- module fragment LeafGrade
open Set Finset MeasureTheory
open ColdStartV13.ImplicitRowTestedSlots (rename)
open ColdStartV13.GaussianSobolev ColdStartV13.ClockMatrixInverse
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.VisitGaussianPhysicalLeaves ColdStartV13.VisitGaussianPhysicalAxisJets
open ColdStartV13.SignedAngularJoinLayout ColdStartV13.VisitGaussianTensorSplits
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowStars
open private ColdStartV13.VisitGaussianPhysicalAxisJets.bank_matrix from ColdStartV13.VisitGaussianPhysicalAxisJets
namespace ColdStartV13.SignedAngularLeafGrade
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "K"=>Option Bool×ι

/-- A genuine augmented matrix jet is evaluated only on the two
original Gaussian inputs, keeping x/r and all carried center labels
as true physical rather than randomly sampled directions. -/
def locatedJet (A:Mat K) (ρ:ℝ) (x:E) (j:ℕ):
    SignedAngularJoinLayout.Field (Slots (Fin j)) K W:=
  fun u z=>matrixTensor (jetMatrix ρ (includeBlock none x+twoBlocks z) A j) u

theorem leaf_all_cuts (A:Mat K) (ρ Λ C:ℝ) (x:E) (j s:ℕ) (H:Leaf ρ Λ C A x j s):
    AllCuts ρ Λ s 0 (C*(j.factorial:ℝ)*Λ^j) (locatedJet A ρ x j):=by
  classical
  intro L R _ _ _ _ _ _ e
  let f:Slots (Fin j)≃Fin j⊕Ends:=Equiv.sumAssoc (Fin j) _ _
  let e':Fin j⊕Ends≃R⊕L:=f.symm.trans e
  have h:=H L R e'
  have he:(fun i k z=>cut e' (bank ρ (matrixField A) j) i k (includeBlock none x+twoBlocks z))=
      layout e (locatedJet A ρ x j):=by
    funext i k z
    let y:=includeBlock none x+twoBlocks z
    change bank ρ (matrixField A) j ((Sum.elim k i) ∘ e') y=
      matrixTensor (jetMatrix ρ y A j) ((Sum.elim k i) ∘ e)
    rw [show bank ρ (matrixField A) j ((Sum.elim k i) ∘ e') y=
      rename f (matrixTensor (jetMatrix ρ y A j)) ((Sum.elim k i) ∘ e') from
      congrFun (ColdStartV13.VisitGaussianPhysicalAxisJets.bank_matrix ρ A j y) _]
    unfold rename
    congr 1
    funext v
    change (Sum.elim k i) (e (f.symm (f v)))=_
    exact congrArg (Sum.elim k i ∘ e) (f.symm_apply_apply v)
  exact he ▸ h

def Grade (ρ Λ:ℝ) (L m:ℕ) (C:ℝ) (A:Mat K) (x:E):Prop:=
    ∀ j s:ℕ,j+s+2*m≤2*L→AllCuts ρ Λ s m (C*(j.factorial:ℝ)*Λ^j) (locatedJet A ρ x j)

theorem leaf_grade (A:Mat K) (ρ Λ C:ℝ) (L:ℕ) (x:E)
    (H:∀j s:ℕ,j+s≤2*L→Leaf ρ Λ C A x j s):
    Grade ρ Λ L 0 C A x:=by
  intro j s h
  exact leaf_all_cuts A ρ Λ C x j s (H j s (by omega))
end
end ColdStartV13.SignedAngularLeafGrade
#print axioms ColdStartV13.SignedAngularLeafGrade.leaf_grade
end


section
-- module fragment MatrixBanks
open Set Finset
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockProductRows ColdStartV13.ClockInverseAllocation
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitGaussianInverseBound ColdStartV13.VisitGaussianInverseSlots
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowStars
open private ColdStartV13.ClockAllSlotMatrixProduct.transpose_tensor from ColdStartV13.ClockAllSlotMatrixProduct
namespace ColdStartV13.SignedAngularMatrixBanks
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "W"=>V ι

omit [Fintype ι] [DecidableEq ι] in
theorem allocation_weight (n:ℕ) (d e:ℝ):
    ((allocations (ι:=ι) n).map (fun p=>d^p.left*e^p.right)).sum=(d+e)^n:=by
  induction n with
  | zero=>simp [allocations,emptyAllocation]
  | succ n ih=>
    simp only [allocations,List.map_append,List.sum_append,List.map_map,Function.comp_def,leftAllocation,rightAllocation]
    have hL: (fun p:Allocation ι n=>d^(p.left+1)*e^p.right)=fun p=>d*(d^p.left*e^p.right):=by
      funext p
      rw [pow_succ',mul_assoc]
    have hR: (fun p:Allocation ι n=>d^p.left*e^(p.right+1))=fun p=>e*(d^p.left*e^p.right):=by
      funext p
      rw [pow_succ']
      ring
    rw [hL,hR,List.sum_map_mul_left,List.sum_map_mul_left,ih,pow_succ']
    ring

omit [DecidableEq ι] in
theorem matrix_mul_smooth (A B:Mat ι) (hA:Smooth A) (hB:Smooth B):
    Smooth (matProduct A B):=by
  intro i j
  exact ContDiff.sum (fun k _=>(hA i k).mul (hB k j))

/-- Across every split, the raw factorial-scaled spatial base of an
actual matrix composition is additive, not multiplicative in the
derivative order. This is the genuine labelled Leibniz sum. -/
theorem matrix_mul_banks (ρ:ℝ) (w:W) (A B:Mat ι) (hA:Smooth A) (hB:Smooth B)
    (N:ℕ) {a b d e:ℝ} (ha:0≤a) (hb:0≤b) (hd:0≤d) (he:0≤e)
    (hA':∀n≤N,Split (jetMatrix ρ w A n) (a*d^n))
    (hB':∀n≤N,Split (jetMatrix ρ w B n) (b*e^n)):
    ∀n≤N,Split (jetMatrix ρ w (matProduct A B) n) (a*b*(d+e)^n):=by
  intro n hn
  rw [jetMatrix_mul ρ w A B hA hB n]
  have ht (p:Allocation ι n) (hp:p∈allocations n):
      Split (matTerm ρ w A B p) ((a*b)*(d^p.left*e^p.right)):=by
    have hLen:=p.length_eq
    have H:=term_bound ρ w A B p hp (show 0≤a*d^p.left by positivity)
      (show 0≤b*e^p.right by positivity)
      (hA' _ (by omega)) (hB' _ (by omega))
    convert H using 1
    ring
  have hf:=split_list (allocations n) (matTerm ρ w A B) (fun p=>(a*b)*(d^p.left*e^p.right)) ht
  rw [List.sum_map_mul_left,allocation_weight] at hf
  exact hf

def tr (A:Mat ι):Mat ι:=fun i j=>A j i

omit [DecidableEq ι] in
theorem tr_smooth (A:Mat ι) (hA:Smooth A):Smooth (tr A):=fun i j=>hA j i

theorem tr_split (ρ:ℝ) (w:W) (A:Mat ι) (n:ℕ) {c:ℝ} (hA:Split (jetMatrix ρ w A n) c):
    Split (jetMatrix ρ w (tr A) n) c:=by
  change allSplits (matrixTensor (ClockAllSlotMatrixProduct.transpose (jetMatrix ρ w A n))) c
  rw [ColdStartV13.ClockAllSlotMatrixProduct.transpose_tensor]
  exact allSplits_rename _ hA
end
end ColdStartV13.SignedAngularMatrixBanks
#print axioms ColdStartV13.SignedAngularMatrixBanks.matrix_mul_banks
#print axioms ColdStartV13.SignedAngularMatrixBanks.tr_split
end


section
-- module fragment MatrixWord
open Finset
open ColdStartV13.ImplicitRowTestedSlots (rename)
open ColdStartV13.GaussianSobolev ColdStartV13.ClockProductRows
open ColdStartV13.ImplicitRowStars ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitGaussianInverseSlots
open private ColdStartV13.ClockAllSlotMatrixProduct.product_tensor ColdStartV13.ClockAllSlotMatrixProduct.transpose_tensor
  ColdStartV13.ClockAllSlotMatrixProduct.joinOrder from ColdStartV13.ClockAllSlotMatrixProduct
namespace ColdStartV13.SignedAngularMatrixWord
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "W"=>V ι

/-- A single actual labelled Leibniz matrix term, before any
Gaussian testing. The same exact slot permutation works at every
physical center/noise point, so arbitrary random splits can follow
this equality, including dense contraction over the center block. -/
theorem literal_term (ρ:ℝ) (A B:Mat ι) {n:ℕ} (p:Allocation ι n) (hp:p∈allocations n):
    ∃ e:((Fin p.left⊕PUnit.{1})⊕(Fin p.right⊕PUnit.{1}))≃Slots (Fin n),
      ∀x:W,matrixTensor (matTerm ρ x A B p)=
        rename e (tensorJoin (matrixTensor (jetMatrix ρ x A p.left))
          (matrixTensor (ClockAllSlotMatrixProduct.transpose (jetMatrix ρ x B p.right)))):=by
  obtain ⟨e,he⟩:=allocation_slots p hp
  let E:=Equiv.sumCongr (Equiv.sumCongr e (Equiv.refl PUnit.{1})) (Equiv.refl PUnit.{1})
  refine ⟨(ColdStartV13.ClockAllSlotMatrixProduct.joinOrder (Fin p.left) (Fin p.right)).trans E,?_⟩
  intro x
  have M:matTerm ρ x A B p=reindex e (product (jetMatrix ρ x A p.left) (jetMatrix ρ x B p.right)):=by
    rw [matTerm_eq]
    funext d i j
    simp only [he]
    rfl
  rw [M,matrixTensor_reindex,ColdStartV13.ClockAllSlotMatrixProduct.product_tensor]
  rfl

end
end ColdStartV13.SignedAngularMatrixWord
#print axioms ColdStartV13.SignedAngularMatrixWord.literal_term
end


section
-- module fragment AllocationFactorial
open Finset
open ColdStartV13.ClockProductRows
namespace ColdStartV13.SignedAngularAllocationFactorial
noncomputable section
variable {ι:Type*}

/-- The labelled allocations in the actual noncommutative matrix
jet account for exactly one Leibniz factor n+1. There is no merely
formal replacement of the allocation list by a new bivariate sum. -/
theorem allocation_factorial (n:ℕ):
    ((allocations (ι:=ι) n).map (fun p=>(p.left.factorial:ℝ)*(p.right.factorial:ℝ))).sum=
      ((n+1).factorial:ℝ):=by
  induction n with
  | zero=>simp [allocations,emptyAllocation]
  | succ n ih=>
    let f:Allocation ι n→ℝ:=fun p=>((p.left+1).factorial:ℝ)*(p.right.factorial:ℝ)
    let g:Allocation ι n→ℝ:=fun p=>(p.left.factorial:ℝ)*((p.right+1).factorial:ℝ)
    have hpair(p:Allocation ι n):f p+g p=((n:ℝ)+2)*((p.left.factorial:ℝ)*(p.right.factorial:ℝ)):=by
      have h:p.left+p.right=n:=p.length_eq
      have hr:((p.left:ℝ)+(p.right:ℝ))=n:=by exact_mod_cast h
      dsimp [f,g]
      rw [Nat.factorial_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul]
      push_cast
      linear_combination ((p.left.factorial:ℝ)*(p.right.factorial:ℝ))*hr
    simp only [allocations,List.map_append,List.sum_append,List.map_map,Function.comp_def,leftAllocation,rightAllocation]
    change (((allocations n).map f).sum+((allocations n).map g).sum)=_
    rw [←List.sum_map_add]
    simp_rw [hpair]
    rw [List.sum_map_mul_left,ih]
    change ((n:ℝ)+2)*((n+1).factorial:ℝ)=((n+1+1).factorial:ℝ)
    conv_rhs => rw [Nat.factorial_succ,Nat.cast_mul]
    push_cast
    ring
end
end ColdStartV13.SignedAngularAllocationFactorial
#print axioms ColdStartV13.SignedAngularAllocationFactorial.allocation_factorial
end


section
-- module fragment CompleteDivergence
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.VisitGaussianCarriedOperator ColdStartV13.VisitGaussianOperator
open ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianSplitRule
open ColdStartV13.VisitGaussianOperatorAlgebra
namespace ColdStartV13.SignedAngularCompleteDivergence
noncomputable section
variable {ι α β σ:Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] [Fintype σ]
local notation "E"=>V ι

def swapTail (A B C:Type):((A×B)×C)≃((A×C)×B) where
  toFun v:=((v.1.1,v.2),v.1.2)
  invFun v:=((v.1.1,v.2),v.1.2)
  left_inv _:=rfl
  right_inv _:=rfl

/-- Outgoing and incoming Gaussian slots keep their exact layout when
a fully arbitrary identity bundle is carried through divergence. -/
theorem complete_divergence {ρ Λ C D:ℝ} (hρ:ρ^2≤1) (hΛ:1≤Λ) (hC:0≤C) (hD:0≤D)
    (T:α→β→ι→E→ℝ) (hT:∀ i j k,Good (T i j k)) (s m:ℕ)
    (hO:Complete ρ Λ (s+1) m C (out T)) (hI:Complete ρ Λ s m D (inn T)):
    Complete ρ Λ s (m+1) (2*(2*(Λ+(s:ℝ)/Λ)*C+Λ*D)) (divKernel ρ T):=by
  intro τ _ _
  let T':(α×τ)→(β×τ)→ι→E→ℝ:=fun i j k=>if i.2=j.2 then T i.1 j.1 k else 0
  have hT'(i:α×τ)(j:β×τ)(k:ι):Good (T' i j k):=by
    unfold T'
    split
    · exact hT _ _ _
    · exact good_const _
  have heO:reindex (Equiv.refl (α×τ)) (swapTail β τ ι) (lift τ (out T))=out T':=rfl
  have heI:reindex (swapTail α τ ι) (Equiv.refl (β×τ)) (lift τ (inn T))=inn T':=rfl
  have HO:=heO ▸ reindex_operator _ _ (hO τ)
  have HI:=heI ▸ reindex_operator _ _ (hI τ)
  have H:=divergence_operator hρ hΛ hC hD T' hT' s m HO HI
  have he:divKernel ρ T'=lift τ (divKernel ρ T):=by
    funext i j z
    by_cases h:i.2=j.2
    · simp [divKernel,T',lift,h]
    · simp [divKernel,T',lift,h,divergence,adjoint,partialD]
  exact he ▸ H

theorem complete_mix {ρ Λ:ℝ} (hΛ:0≤Λ) (c:σ→ℝ) (hc:∀ l,|c l|≤1)
    (A:σ→α→β→E→ℝ) (hA:∀l i j,Good (A l i j)) (C:σ→ℝ) (hC:∀l,0<C l)
    {s m:ℕ} (H:∀ l,Complete ρ Λ s m (C l) (A l)):
    Complete ρ Λ s m (∑l,C l) (mix c A):=by
  intro τ _ _
  have H':=mix_op hΛ c hc (fun l=>lift τ (A l)) (fun l=>lift_good (A l) (hA l)) C hC (fun l=>H l τ)
  have he:mix c (fun l=>lift τ (A l))=lift τ (mix c A):=by
    funext i j z
    by_cases h:i.2=j.2 <;> simp [mix,lift,h]
  exact he ▸ H'
end
end ColdStartV13.SignedAngularCompleteDivergence
#print axioms ColdStartV13.SignedAngularCompleteDivergence.complete_divergence
#print axioms ColdStartV13.SignedAngularCompleteDivergence.complete_mix
end


section
-- module fragment SumTerms
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianOperatorAlgebra ColdStartV13.VisitGaussianOperator
open ColdStartV13.VisitGaussianCarriedOperator ColdStartV13.VisitGaussianFactorialBudget
open ColdStartV13.SignedAngularCompleteDivergence
namespace ColdStartV13.SignedAngularSumTerms
noncomputable section
variable {ι α β:Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
local notation "E"=>V ι

theorem complete_mono {ρ Λ C D:ℝ} (hΛ:0≤Λ) (hC:0≤C) (hCD:C≤D)
    {s m:ℕ} {T:α→β→E→ℝ} (H:Complete ρ Λ s m C T):
    Complete ρ Λ s m D T:=fun τ _ _=>mono_price hΛ hC hCD (H τ)

theorem complete_loss_mono {ρ Λ C:ℝ} {s m n:ℕ} (hm:m≤n)
    {T:α→β→E→ℝ} (H:Complete ρ Λ s m C T):
    Complete ρ Λ s n C T:=by
  intro τ _ _ V hV M hM HB
  exact H τ V hV M hM (fun k hk=>HB k (by omega))

theorem list_sum_as_table {A:Type*} (xs:List A) (f:A→ℝ):
    (∑ j:Fin xs.length,f (xs.get j))=(xs.map f).sum:=by
  rw [←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map xs f)

theorem complete_term_sum {A:Type} {ρ Λ C:ℝ} (hΛ:0≤Λ) (s m:ℕ)
    (xs:List A) (eval:A→α→β→E→ℝ) (price:A→ℝ) (loss:A→ℕ)
    (hp:∀a∈xs,0<price a) (hl:∀a∈xs,loss a≤m)
    (hG:∀a∈xs,∀i j,Good (eval a i j))
    (h:∀a∈xs,Complete ρ Λ s (loss a) (price a) (eval a)) (hC:(xs.map price).sum≤C):
    Complete ρ Λ s m C (fun i j z=>(xs.map (fun a=>eval a i j z)).sum):=by
  let c:Fin xs.length→ℝ:=fun i=>price (xs.get i)
  let T:Fin xs.length→α→β→E→ℝ:=fun i=>eval (xs.get i)
  have hC':(∑j,c j)≤C:=(list_sum_as_table xs price).trans_le hC
  have h₀:0≤∑j,c j:=sum_nonneg fun j _=>(hp _ (List.get_mem xs j)).le
  have H:=complete_mix hΛ (fun _:Fin xs.length=>1) (fun _=>by norm_num) T
    (fun j=>hG _ (List.get_mem xs j)) c (fun j=>hp _ (List.get_mem xs j))
    (fun j=>complete_loss_mono (hl _ (List.get_mem xs j)) (h _ (List.get_mem xs j)))
  have H':=complete_mono hΛ h₀ hC' H
  have he:mix (fun _:Fin xs.length=>1) T=(fun i j z=>(xs.map (fun a=>eval a i j z)).sum):=by
    funext i j z
    simpa only [mix,T,one_mul] using list_sum_as_table xs (fun a=>eval a i j z)
  exact he ▸ H'

end
end ColdStartV13.SignedAngularSumTerms
#print axioms ColdStartV13.SignedAngularSumTerms.complete_term_sum
end


section
-- module fragment GradeProduct
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.ClockProductRows
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.ClockMatrixInverse
open ColdStartV13.VisitGaussianPhysicalLeaves ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowStars
open ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianCarriedOperator ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.SignedAngularLeafGrade ColdStartV13.SignedAngularJoinLayout ColdStartV13.SignedAngularJoinAllCuts
open ColdStartV13.SignedAngularMatrixWord ColdStartV13.SignedAngularMatrixBanks
open ColdStartV13.SignedAngularAllocationFactorial ColdStartV13.SignedAngularSumTerms
open private ColdStartV13.ClockAllSlotMatrixProduct.transpose_tensor ColdStartV13.ClockAllSlotMatrixProduct.swapEnds
  from ColdStartV13.ClockAllSlotMatrixProduct
namespace ColdStartV13.SignedAngularGradeProduct
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "K"=>Option Bool×ι

def GoodJets (A:Mat K) (ρ:ℝ) (x:E):Prop:=
  ∀j u,Good (locatedJet A ρ x j u)

def renameField {S T:Type} (e:S≃T) (F₀:Field S K W):Field T K W:=
  fun u=>F₀ (u ∘ e)

theorem rename_allCuts {S T:Type} (e:S≃T) {ρ Λ C:ℝ} {s m:ℕ} {F₀:Field S K W}
    (h:AllCuts ρ Λ s m C F₀):
    AllCuts ρ Λ s m C (renameField e F₀):=by
  intro L R _ _ _ _ _ _ δ
  exact h L R (e.trans δ)

theorem transpose_read (A:Mat K) (ρ:ℝ) (x:E) (j:ℕ):
    locatedJet (tr A) ρ x j=renameField (ColdStartV13.ClockAllSlotMatrixProduct.swapEnds (Fin j)) (locatedJet A ρ x j):=by
  funext w z
  change matrixTensor (ClockAllSlotMatrixProduct.transpose (jetMatrix ρ (includeBlock none x+twoBlocks z) A j)) w=_
  rw [ColdStartV13.ClockAllSlotMatrixProduct.transpose_tensor]
  rfl

theorem transpose_grade {A:Mat K} {ρ Λ C:ℝ} {L m:ℕ} {x:E} (H:Grade ρ Λ L m C A x):
    Grade ρ Λ L m C (tr A) x:=by
  intro j s hs
  rw [transpose_read]
  exact rename_allCuts _ (H j s hs)

theorem transpose_good {A:Mat K} {ρ:ℝ} {x:E} (hA:GoodJets A ρ x):
    GoodJets (tr A) ρ x:=by
  intro j u
  rw [transpose_read]
  exact hA j _

def termLocated (ρ:ℝ) (x:E) (A B:Mat K) {j:ℕ} (p:Allocation K j):
    Field (Slots (Fin j)) K W:=
  fun u z=>matrixTensor (matTerm ρ (includeBlock none x+twoBlocks z) A B p) u

theorem split_term_read (ρ:ℝ) (x:E) (A B:Mat K) {j:ℕ} (p:Allocation K j) (hp:p∈allocations j):
    ∃ e:((Fin p.left⊕PUnit.{1})⊕(Fin p.right⊕PUnit.{1}))≃Slots (Fin j),
      termLocated ρ x A B p=renameField e (stitched (locatedJet A ρ x p.left) (locatedJet (tr B) ρ x p.right)):=by
  obtain ⟨e,he⟩:=literal_term ρ A B p hp
  refine ⟨e,?_⟩
  funext u z
  let y:=includeBlock none x+twoBlocks z
  change matrixTensor (matTerm ρ y A B p) u=_
  rw [he y]
  rfl

theorem term_good (ρ:ℝ) (x:E) (A B:Mat K) {j:ℕ} (p:Allocation K j) (hp:p∈allocations j)
    (hA:GoodJets A ρ x) (hB:GoodJets B ρ x) (u:Slots (Fin j)→K):
    Good (termLocated ρ x A B p u):=by
  obtain ⟨e,he⟩:=split_term_read ρ x A B p hp
  rw [he]
  exact Good.finSum univ _ (fun k _=>(hA _ _).times ((transpose_good hB) _ _))

set_option maxHeartbeats 450000 in
/-- Exact product step for the manuscript's factorial weighted
random-test induction. Test losses add; the count of labelled
Leibniz allocations is absorbed by a single factor 2L+1. -/
theorem grade_product {ρ Λ a b:ℝ} (hΛ:0<Λ) (ha:0<a) (hb:0<b) {L m n:ℕ} {x:E} (A B:Mat K)
    (hA:Smooth A) (hB:Smooth B) (hAg:GoodJets A ρ x) (hBg:GoodJets B ρ x)
    (HA:Grade ρ Λ L m a A x) (HB:Grade ρ Λ L n b B x):
    Grade ρ Λ L (m+n) ((((2*L:ℕ):ℝ)+1)*a*b) (matProduct A B) x:=by
  intro j s hs L₀ R₀ _ _ _ _ _ _ δ
  let cp:=fun (p:Allocation K j)=>(a*(p.left.factorial:ℝ)*Λ^p.left)*(b*(p.right.factorial:ℝ)*Λ^p.right)
  let V:=fun (p:Allocation K j)=>layout δ (termLocated ρ x A B p)
  have hCp(p:Allocation K j)(hp:p∈allocations j):Complete ρ Λ s (m+n) (cp p) (V p):=by
    obtain ⟨e,he⟩:=split_term_read ρ x A B p hp
    have hl:=p.length_eq
    have : Nonempty (Fin p.left⊕PUnit.{1}):=⟨.inr PUnit.unit⟩
    have : Nonempty (Fin p.right⊕PUnit.{1}):=⟨.inr PUnit.unit⟩
    have H₀:AllCuts ρ Λ s (m+n) (cp p) (stitched (locatedJet A ρ x p.left) (locatedJet (tr B) ρ x p.right)):=
      all_cuts_join s m n (locatedJet A ρ x p.left) (locatedJet (tr B) ρ x p.right)
        (hAg p.left) ((transpose_good hBg) p.right)
        (HA p.left s (by omega)) (HA p.left (s+n) (by omega))
        ((transpose_grade HB) p.right s (by omega)) ((transpose_grade HB) p.right (s+m) (by omega))
    have H:=rename_allCuts e H₀
    exact (he.symm ▸ H) L₀ R₀ δ
  have hSum:((allocations j).map cp).sum≤
      ((((2*L:ℕ):ℝ)+1)*a*b)*(j.factorial:ℝ)*Λ^j:=by
    have hcp(p:Allocation K j):cp p=(a*b*Λ^j)*((p.left.factorial:ℝ)*(p.right.factorial:ℝ)):=by
      calc
        cp p=(a*b*Λ^(p.left+p.right))*((p.left.factorial:ℝ)*(p.right.factorial:ℝ)):=by dsimp [cp];rw [pow_add];ring
        _=(a*b*Λ^j)*((p.left.factorial:ℝ)*(p.right.factorial:ℝ)):=
          congrArg (fun q:ℕ=>(a*b*Λ^q)*((p.left.factorial:ℝ)*(p.right.factorial:ℝ))) p.length_eq
    rw [show cp=(fun p:Allocation K j=>(a*b*Λ^j)*((p.left.factorial:ℝ)*(p.right.factorial:ℝ)))
      from funext hcp,List.sum_map_mul_left,allocation_factorial,Nat.factorial_succ,Nat.cast_mul]
    have hj:((j:ℕ):ℝ)≤(2*L:ℕ):=by exact_mod_cast (show j≤2*L by omega)
    have he: (a*b*Λ^j)*(((j+1:ℕ):ℝ)*(j.factorial:ℝ))=
        ((j+1:ℕ):ℝ)*(a*b*Λ^j*(j.factorial:ℝ)):=by ring
    rw [he]
    have ht:=mul_le_mul_of_nonneg_right (show ((j+1:ℕ):ℝ)≤((2*L:ℕ):ℝ)+1 by exact_mod_cast Nat.succ_le_succ (by omega : j≤2*L))
      (show 0≤a*b*Λ^j*(j.factorial:ℝ) by positivity)
    exact ht.trans_eq (by ring)
  have H:=complete_term_sum hΛ.le s (m+n) (allocations j) V cp (fun _=>m+n)
    (fun p _=>by dsimp [cp];positivity) (fun _ _=>le_rfl)
    (fun p hp i o=>term_good ρ x A B p hp hAg hBg _) hCp hSum
  have hE:layout δ (locatedJet (matProduct A B) ρ x j)=(fun i o z=>((allocations j).map (fun a=>V a i o z)).sum):=by
    funext i o z
    change matrixTensor (jetMatrix ρ _ (matProduct A B) j) (Sum.elim o i ∘ δ)=_
    rw [jetMatrix_mul _ _ _ _ hA hB]
    rfl
  exact hE.symm ▸ H
end
end ColdStartV13.SignedAngularGradeProduct
#print axioms ColdStartV13.SignedAngularGradeProduct.grade_product
end

end
