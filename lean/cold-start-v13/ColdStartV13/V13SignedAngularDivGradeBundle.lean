import ColdStartV13.VisitGaussianCarriedOperator
import ColdStartV13.V13SignedAngularAxisPrefixBundle
import ColdStartV13.V13SignedAngularProductBundle

noncomputable section
local instance (priority := low) divAuxChoiceDecEq (A:Type) : DecidableEq A := Classical.typeDecidableEq A


section
-- module fragment OperatorRestrict
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianCarriedOperator
open ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianMultiplier ColdStartV13.VisitAllGaussianEnergy
namespace ColdStartV13.SignedAngularOperatorRestrict
noncomputable section
variable {ι α β α' β':Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
local notation "E"=>V ι

def extendIn (e:α'↪α) (f:α'→E→ℝ):α→E→ℝ:=
  Function.extend e f (fun _ _=>0)

omit [DecidableEq ι] [Fintype α] [Fintype α'] in
@[simp] theorem extendIn_apply (e:α'↪α) (f:α'→E→ℝ) (a:α'):
    extendIn e f (e a)=f a:=e.injective.extend_apply _ _ _

omit [DecidableEq ι] [Fintype α] [Fintype α'] in
theorem extendIn_zero (e:α'↪α) (f:α'→E→ℝ) {a:α} (h:a∉range e):
    extendIn e f a=fun _=>0:=Function.extend_apply' _ _ _ h

theorem sd_zero (ρ:ℝ) (ds:List ι):scaledDerivatives ρ ds (fun _:E=>0)=(fun _=>0):=by
  induction ds with
  | nil=>rfl
  | cons j ds ih=>simp [scaledDerivatives,ih,partialD]

omit [Fintype α] in
theorem extend_good (e:α'↪α) (f:α'→E→ℝ) (hF:∀i,Good (f i)) (a:α):Good (extendIn e f a):=by
  by_cases h:a∈range e
  · obtain ⟨i,rfl⟩:=h
    simp only [extendIn_apply]
    exact hF i
  · rw [extendIn_zero e f h]
    exact good_const _

theorem enlarge_energy (e:α'↪α) (f:α'→E→ℝ) (ρ:ℝ) (n:ℕ):
    familyEnergy ρ n (extendIn e f)=familyEnergy ρ n f:=by
  classical
  unfold familyEnergy
  apply sum_congr rfl
  intro w _
  rw [←sum_subset (s₁:=univ.map e) (subset_univ _) (fun i _ h=>?_)]
  · simp only [sum_map,extendIn_apply]
  · have hR:i∉range e:=by
      rintro ⟨a,rfl⟩
      exact h (mem_map.mpr ⟨_,mem_univ _,rfl⟩)
    rw [extendIn_zero e f hR,sd_zero]
    simp [price]

omit [DecidableEq ι] [Fintype β] [Fintype β'] in
theorem restrict_action (e:α'↪α) (d:β'↪β) (T:α→β→E→ℝ) (V:α'→E→ℝ) (b:β'):
    act (fun i j=>T (e i) (d j)) V b=act T (extendIn e V) (d b):=by
  classical
  funext z
  unfold act
  rw [←sum_subset (s₁:=univ.map e) (subset_univ _) (fun i _ hi=>?_)]
  · simp only [sum_map,extendIn_apply]
  · have hR:i∉range e:=by
      rintro ⟨a,rfl⟩
      exact hi (mem_map.mpr ⟨_,mem_univ _,rfl⟩)
    rw [extendIn_zero e V hR,mul_zero]

theorem smaller_energy (e:β'↪β) (f:β→E→ℝ) (ρ:ℝ) (n:ℕ):
    familyEnergy ρ n (f ∘ e)≤familyEnergy ρ n f:=by
  classical
  unfold familyEnergy
  apply sum_le_sum
  intro w _
  rw [show (∑ i:β',price (scaledDerivatives ρ (List.ofFn w) ((f ∘ e) i)))=
      ∑ i∈univ.map e,price (scaledDerivatives ρ (List.ofFn w) (f i)) by simp only [sum_map,Function.comp_apply]]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>integral_nonneg (fun _=>sq_nonneg _))

theorem restrict_operator (e:α'↪α) (d:β'↪β) {ρ Λ C:ℝ} {s m:ℕ} {T:α→β→E→ℝ}
    (H:Operator ρ Λ s m C T):
    Operator ρ Λ s m C (fun i j=>T (e i) (d j)):=by
  intro V hV M hM HB n hn
  have H':=H (extendIn e V) (extend_good e V hV) M hM
    (fun k hk=>(enlarge_energy e V ρ k).trans_le (HB k hk)) n hn
  have he:act (fun i j=>T (e i) (d j)) V=(act T (extendIn e V)) ∘ d:=
    funext (restrict_action e d T V)
  rw [he]
  exact (smaller_energy d _ ρ n).trans H'

/-- Restricting original coefficient slots to their actual Gaussian
or center coordinate subspace does not change the Sobolev operator
price, even with arbitrarily many carried indices. -/
theorem restrict_complete (e:α'↪α) (d:β'↪β) {ρ Λ C:ℝ} {s m:ℕ} {T:α→β→E→ℝ}
    (H:Complete ρ Λ s m C T):
    Complete ρ Λ s m C (fun i j=>T (e i) (d j)):=by
  intro τ _ _
  have h:=restrict_operator (e.prodMap (Function.Embedding.refl τ))
    (d.prodMap (Function.Embedding.refl τ)) (H τ)
  exact h
def extendOp (e:α'↪α) (d:β'↪β) (T:α'→β'→E→ℝ):α→β→E→ℝ:=
  Function.extend e (fun i=>extendIn d (T i)) (fun _ _ _=>0)

omit [DecidableEq ι] [Fintype β] in
theorem extend_action (e:α'↪α) (d:β'↪β) (T:α'→β'→E→ℝ) (V:α→E→ℝ):
    act (extendOp e d T) V=extendIn d (act T (V ∘ e)):=by
  classical
  funext j z
  unfold act
  rw [←sum_subset (s₁:=univ.map e) (subset_univ _) (fun i _ hi=>?_)]
  · simp_rw [sum_map,extendOp,e.injective.extend_apply]
    by_cases h:j∈range d
    · obtain ⟨b,rfl⟩:=h
      simp only [extendIn_apply,Function.comp_apply]
    · simp only [extendIn_zero d _ h,zero_mul,sum_const_zero]
  · have hR:i∉range e:=by
      rintro ⟨a,rfl⟩
      exact hi (mem_map.mpr ⟨_,mem_univ _,rfl⟩)
    simp only [extendOp,Function.extend_apply' _ _ _ hR,zero_mul]

theorem extend_operator (e:α'↪α) (d:β'↪β) {ρ Λ C:ℝ} {s m:ℕ} {T:α'→β'→E→ℝ}
    (h:Operator ρ Λ s m C T):
    Operator ρ Λ s m C (extendOp e d T):=by
  intro V hV M hM HB n hn
  rw [extend_action,enlarge_energy]
  exact h (V ∘ e) (fun i=>hV _) M hM (fun k hk=>(smaller_energy e V ρ k).trans (HB k hk)) n hn

/-- Center slots are reinserted by zero-padding, not by charging
an ambient Euclidean-to-Gaussian norm factor. -/
theorem extend_complete (e:α'↪α) (d:β'↪β) {ρ Λ C:ℝ} {s m:ℕ} {T:α'→β'→E→ℝ}
    (H:Complete ρ Λ s m C T):
    Complete ρ Λ s m C (extendOp e d T):=by
  intro τ _ _
  let e':α'×τ↪α×τ:=e.prodMap (Function.Embedding.refl τ)
  let d':β'×τ↪β×τ:=d.prodMap (Function.Embedding.refl τ)
  have H':=extend_operator e' d' (H τ)
  have he:extendOp e' d' (lift τ T)=lift τ (extendOp e d T):=by
    funext i j z
    by_cases hi:i.1∈range e
    · obtain ⟨a,ha⟩:=hi
      have hi':e' (a,i.2)=i:=Prod.ext ha rfl
      rw [←hi']
      unfold extendOp
      rw [e'.injective.extend_apply]
      change extendIn d' (lift τ T (a,i.2)) j z=
        (if i.2=j.2 then Function.extend e (fun i=>extendIn d (T i)) (fun _ _ _=>0) (e a) j.1 else 0) z
      rw [e.injective.extend_apply]
      by_cases hj:j.1∈range d
      · obtain ⟨b,hb⟩:=hj
        have hj':d' (b,j.2)=j:=Prod.ext hb rfl
        rw [←hj']
        simp only [extendIn_apply]
        change lift τ T (a,i.2) (b,j.2) z=(if i.2=j.2 then extendIn d (T a) (d b) else 0) z
        by_cases hh:i.2=j.2 <;> simp [lift,hh]
      · have hj':j∉range d':=by
          rintro ⟨t,ht⟩
          exact hj ⟨t.1,congrArg Prod.fst ht⟩
        rw [extendIn_zero d' _ hj',extendIn_zero d _ hj]
        split <;> rfl
    · have hi':i∉range e':=by
        rintro ⟨t,ht⟩
        exact hi ⟨t.1,congrArg Prod.fst ht⟩
      simp only [extendOp,Function.extend_apply' _ _ _ hi',lift,Function.extend_apply' _ _ _ hi]
      split <;> rfl
  exact he ▸ H'

end
end ColdStartV13.SignedAngularOperatorRestrict
#print axioms ColdStartV13.SignedAngularOperatorRestrict.restrict_complete
#print axioms ColdStartV13.SignedAngularOperatorRestrict.extend_complete
end


section
-- module fragment MaskComplete
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianMultiplier ColdStartV13.VisitAllGaussianEnergy
open ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianCarriedOperator ColdStartV13.VisitGaussianOperator
open ColdStartV13.SignedAngularOperatorRestrict
namespace ColdStartV13.SignedAngularMaskComplete
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {ι α β:Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
local notation "E"=>V ι

def maskField {A:Type} (p:A→Prop) (V:A→E→ℝ):A→E→ℝ:=fun i=>if p i then V i else 0

def maskOp (p:α→Prop) (q:β→Prop) (T:α→β→E→ℝ):α→β→E→ℝ:=
  fun i j=>if p i∧q j then T i j else 0

theorem mask_good {A:Type} (p:A→Prop) (V:A→E→ℝ) (hV:∀i,Good (V i)) (i:A):
    Good (maskField p V i):=by
  unfold maskField
  split
  · exact hV _
  · exact good_const 0

theorem mask_energy {A:Type} [Fintype A] (p:A→Prop) (V:A→E→ℝ) (ρ:ℝ) (n:ℕ):
    familyEnergy ρ n (maskField p V)≤familyEnergy ρ n V:=by
  unfold familyEnergy
  apply sum_le_sum
  intro d _
  apply sum_le_sum
  intro i _
  by_cases hi:p i
  · simp [maskField,hi]
  · simp only [maskField,ite_eq_right hi]
    rw [show scaledDerivatives ρ (List.ofFn d) (0:E→ℝ)=(fun _=>0) by exact sd_zero ρ _]
    simp only [price,zero_pow (by decide : 2≠0),integral_zero]
    exact integral_nonneg (fun _=>sq_nonneg _)

omit [DecidableEq ι] [Fintype β] in
theorem mask_action (p:α→Prop) (q:β→Prop) (T:α→β→E→ℝ) (V:α→E→ℝ):
    act (maskOp p q T) V=maskField q (act T (maskField p V)):=by
  funext j z
  by_cases hj:q j
  · simp only [act,maskOp,maskField,ite_eq_left hj]
    apply sum_congr rfl
    intro i _
    by_cases hi:p i <;> simp [hi,hj]
  · simp [act,maskOp,maskField,hj]

theorem mask_operator (p:α→Prop) (q:β→Prop) {ρ Λ C:ℝ} {s m:ℕ} {T:α→β→E→ℝ}
    (H:Operator ρ Λ s m C T):
    Operator ρ Λ s m C (maskOp p q T):=by
  intro V hV M hM hb n hn
  have H':=H (maskField p V) (mask_good p V hV) M hM
    (fun k hk=>(mask_energy p V ρ k).trans (hb k hk)) n hn
  rw [mask_action]
  exact (mask_energy q (act T (maskField p V)) ρ n).trans H'

/-- Slot projections that drop a center or retain only an actual
Gaussian index set are contractions in every complete cut norm.
This proves the zero-column pad at any exterior slot placement. -/
theorem mask_complete (p:α→Prop) (q:β→Prop) {ρ Λ C:ℝ} {s m:ℕ} {T:α→β→E→ℝ}
    (H:Complete ρ Λ s m C T):
    Complete ρ Λ s m C (maskOp p q T):=by
  intro τ _ _
  have H':=mask_operator (p ∘ (Prod.fst:α×τ→α)) (q ∘ (Prod.fst:β×τ→β)) (H τ)
  have he:maskOp (p ∘ (Prod.fst:α×τ→α)) (q ∘ (Prod.fst:β×τ→β)) (lift τ T)=lift τ (maskOp p q T):=by
    funext i j z
    by_cases h:i.2=j.2 <;> by_cases hi:p i.1 <;> by_cases hj:q j.1 <;> simp [maskOp,lift,h,hi,hj]
  exact he ▸ H'
end
end ColdStartV13.SignedAngularMaskComplete
#print axioms ColdStartV13.SignedAngularMaskComplete.mask_complete
end


section
-- module fragment TypedDivergenceStep
open Set Finset MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.SignedAngularActiveCommutator ColdStartV13.SignedAngularCompleteDivergence
open ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianCarriedOperator
open ColdStartV13.VisitGaussianSplitRule ColdStartV13.VisitGaussianOperatorAlgebra
open ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianFactorialBudget
namespace ColdStartV13.SignedAngularTypedDivergenceStep
noncomputable section
variable {ι α β:Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "X"=>V (Option Bool×ι)
local notation "N"=>Bool×ι
local notation "J"=>Option Bool×ι

def diffPhysical (ρ:ℝ) (x:E) (T:α→β→N→X→ℝ) {j:ℕ}
    (d:α→β→Fin (j+1)→J) (i:α) (o:β) (k:N) (z:W):ℝ:=
  scaledDerivatives ρ (List.ofFn (d i o)) (T i o k) (pull x z)

def remPhysical (ρ:ℝ) (x:E) (T:α→β→N→X→ℝ) {j:ℕ}
    (d:α→β→Fin (j+1)→J) (p:Fin (j+1)) (i:α) (o:β) (z:W):ℝ:=
  scaledDerivatives ρ (List.ofFn (Fin.removeNth p (d i o))) (zeroCenter (T i o) (d i o p)) (pull x z)

def divPhysical (ρ:ℝ) (x:E) (T:α→β→N→X→ℝ) {j:ℕ}
    (d:α→β→Fin (j+1)→J) (i:α) (o:β) (z:W):ℝ:=
  scaledDerivatives ρ (List.ofFn (d i o)) (fun p=>ρ*divergence (zeroCenter (T i o)) p) (pull x z)

omit [Fintype α] [Fintype β] in
theorem decompose (ρ:ℝ) (x:E) (T:α→β→N→X→ℝ) (hT:∀i o k,ContDiff ℝ ∞ (T i o k))
    {j:ℕ} (d:α→β→Fin (j+1)→J):
    let K:=fun u:Option (Fin (j+1))=>u.elim (divKernel ρ (diffPhysical ρ x T d)) (remPhysical ρ x T d)
    let a:=fun u:Option (Fin (j+1))=>u.elim 1 (fun _=>ρ^2)
    divPhysical ρ x T d=mix a K:=by
  intro K a
  funext i o z
  unfold divPhysical
  rw [original_active_commutator ρ (T i o) (hT i o) x z j]
  simp only [mix,Fintype.sum_option,K,a,Option.elim_none,Option.elim_some,one_mul,divKernel,←mul_sum]
  rfl

/-- Full spatial gradients of the actual active-noise divergence have
one-test derivative loss, across any augmented slot layout. The j+1
differentiated slots can include physical center coordinates, yet
the Gaussian score and gradient use exactly the two original seeds. -/
theorem typed_step {ρ Λ C D B:ℝ} (hρ:ρ^2≤1) (hΛ:1≤Λ) (hC:0<C) (hD:0<D) (hB:0<B)
    (x:E) (T:α→β→N→X→ℝ) (hT:∀ i o k,ContDiff ℝ ∞ (T i o k)) {j:ℕ}
    (d:α→β→Fin (j+1)→J) (s m:ℕ)
    (hDiff:∀ i o k,Good (diffPhysical ρ x T d i o k))
    (hRemGood:∀ p i o,Good (remPhysical ρ x T d p i o))
    (hOut:Complete ρ Λ (s+1) m C (out (diffPhysical ρ x T d)))
    (hIn:Complete ρ Λ s m D (inn (diffPhysical ρ x T d)))
    (hRem:∀ p,Complete ρ Λ s m B (remPhysical ρ x T d p)):
    Complete ρ Λ s (m+1)
      (2*(2*(Λ+(s:ℝ)/Λ)*C+Λ*D)+((j+1:ℕ):ℝ)*B) (divPhysical ρ x T d):=by
  let A:=2*(2*(Λ+(s:ℝ)/Λ)*C+Λ*D)
  let K:=fun u:Option (Fin (j+1))=>u.elim (divKernel ρ (diffPhysical ρ x T d)) (remPhysical ρ x T d)
  let a:=fun u:Option (Fin (j+1))=>u.elim 1 (fun _=>ρ^2)
  let cost:=fun u:Option (Fin (j+1))=>u.elim A (fun _=>B)
  have hΛ':0<Λ:=zero_lt_one.trans_le hΛ
  have hAg:0<A:=by dsimp [A];positivity
  have hK (u:Option (Fin (j+1))) (i:α) (o:β):Good (K u i o):=by
    cases u with
    | none=>exact Good.div (hDiff i o) ρ
    | some p=>exact hRemGood p i o
  have hCost(u:Option (Fin (j+1))):0<cost u:=by cases u with | none=>exact hAg | some p=>exact hB
  have hCoeff(u:Option (Fin (j+1))):|a u|≤1:=by
    cases u with
    | none=>simp [a]
    | some p=>exact (abs_of_nonneg (sq_nonneg ρ)).le.trans hρ
  have hKK(u:Option (Fin (j+1))):Complete ρ Λ s (m+1) (cost u) (K u):=by
    cases u with
    | none=>exact complete_divergence hρ hΛ hC.le hD.le _ hDiff s m hOut hIn
    | some p=>
      intro τ _ _ V hV M hM HB
      exact hRem p τ V hV M hM (fun n hn=>HB n (by omega))
  have HS:=complete_mix hΛ'.le a hCoeff K hK cost hCost hKK
  have hSum:(∑u,cost u)=A+((j+1:ℕ):ℝ)*B:=by simp [cost,Fintype.sum_option,add_comm]
  rw [hSum] at HS
  rw [decompose ρ x T hT d]
  exact HS
end
end ColdStartV13.SignedAngularTypedDivergenceStep
#print axioms ColdStartV13.SignedAngularTypedDivergenceStep.typed_step
end


section
-- module fragment DivSlots
open ColdStartV13.ClockAllSlotMatrixProduct
namespace ColdStartV13.SignedAngularDivSlots

/-- The gradient endpoint becomes the newest physical derivative
slot, while the active Gaussian contraction acquires a separate
port in the undifferentiated coefficient. -/
def gradPort (j:ℕ):(Slots (Fin j)⊕PUnit.{1})≃Slots (Fin (j+1)) where
  toFun
    | .inl (.inl (.inl k))=>.inl (.inl k.castSucc)
    | .inl (.inl (.inr row))=>.inl (.inr row)
    | .inl (.inr _)=>.inl (.inl (Fin.last j))
    | .inr k=>.inr k
  invFun
    | .inl (.inl k)=>Fin.lastCases (.inl (.inr PUnit.unit)) (fun i=>.inl (.inl (.inl i))) k
    | .inl (.inr row)=>.inl (.inl (.inr row))
    | .inr k=>.inr k
  left_inv v:=by rcases v with ((⟨k|k⟩|⟨⟩)|k) <;> simp [Fin.lastCases_last,Fin.lastCases_castSucc]
  right_inv v:=by
    rcases v with (⟨k|row⟩|k)
    · refine Fin.lastCases (by simp) (fun i=>by simp) k
    · rfl
    · rfl

/-- Reindex the child after one deleted physical derivative is
used as the zero-padded Gaussian coefficient column. No sum
or trace, and hence no dimension, appears in this change. -/
def moveColumn (j:ℕ) : Slots (Fin j) ≃ (Fin j⊕PUnit.{1})⊕PUnit.{1} where
  toFun
    | .inl (.inl k)=>.inl (.inl k)
    | .inl (.inr row)=>.inr row
    | .inr k=>.inl (.inr k)
  invFun
    | .inl (.inl k)=>.inl (.inl k)
    | .inl (.inr k)=>.inr k
    | .inr row=>.inl (.inr row)
  left_inv:=by rintro ((k|k)|k) <;> rfl
  right_inv:=by rintro ((k|k)|k) <;> rfl

def inputWord (j:ℕ):(Fin j⊕PUnit.{1})≃Fin (j+1):=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique PUnit.{1} (Fin 1))).trans finSumFinEquiv

def selectColumn (j:ℕ) (p:Fin (j+1)) : (Fin j⊕PUnit.{1})≃Fin (j+1) :=
  Equiv.ofBijective (Sum.elim p.succAbove (fun _=>p)) (by
    apply (Fintype.bijective_iff_surjective_and_card _).2
    refine ⟨?_,by simp⟩
    intro k
    by_cases h:k=p
    · exact ⟨.inr PUnit.unit,h.symm⟩
    · obtain ⟨i,rfl⟩:=Fin.exists_succAbove_eq h
      exact ⟨.inl i,rfl⟩)

def deletionPerm (j:ℕ) (p:Fin (j+1)) : Slots (Fin j)≃Slots (Fin j):=
  (moveColumn j).trans ((Equiv.sumCongr ((selectColumn j p).trans (inputWord j).symm) (Equiv.refl _)).trans
    (moveColumn j).symm)

end ColdStartV13.SignedAngularDivSlots
end


section
-- module fragment PhysicalGradRead
open Set Finset MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockProductRows ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.SignedAngularLeafGrade ColdStartV13.SignedAngularActiveCommutator
open ColdStartV13.SignedAngularTypedDivergenceStep
open private ColdStartV13.GaussianSobolevGrowth.div_smooth ColdStartV13.GaussianSobolevGrowth.partial_smooth from ColdStartV13.GaussianSobolevGrowth
open private ColdStartV13.VisitGaussianSplitRule.append_sd from ColdStartV13.VisitGaussianSplitRule
namespace ColdStartV13.SignedAngularPhysicalGradRead
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "K"=>Option Bool×ι
local notation "X"=>V (Option Bool×ι)
local notation "N"=>Bool×ι

def noiseRow (A:Mat K) (i:K) (n:N):X→ℝ:=A i (twoCoordinates n)

def actualGradDiv (ρ:ℝ) (A:Mat K):Mat K:=fun i j y=>
  ρ*partialD j (fun w=>ρ*divergence (zeroCenter (noiseRow A i)) w) y

theorem smoothFlat (ρ:ℝ) (A:Mat K) (hA:Smooth A):Smooth (actualGradDiv ρ A):=by
  intro i j
  have h₀(k:K):ContDiff ℝ ∞ (zeroCenter (noiseRow A i) k):=by
    rcases k with ⟨e,d⟩
    cases e <;> first | exact contDiff_const | exact hA _ _
  have hDiv:=ColdStartV13.GaussianSobolevGrowth.div_smooth (zeroCenter (noiseRow A i)) h₀
  exact contDiff_const.mul
    (ColdStartV13.GaussianSobolevGrowth.partial_smooth (contDiff_const.mul hDiv) j)

def cutDirs {α β:Type} {n:ℕ} (u:α→β→Slots (Fin n)→K)
    (i:α) (o:β):Fin (n+1)→K:=
  Fin.snoc (fun k=>u i o (.inl (.inl k))) (u i o (.inr PUnit.unit))

def cutRows {α β:Type} {n:ℕ} (A:Mat K) (u:α→β→Slots (Fin n)→K)
    (i:α) (o:β) (k:N):X→ℝ:=noiseRow A (u i o (.inl (.inr PUnit.unit))) k

/-- The full mixed spatial jet of ∇δ is precisely the typed
two-seed divergence kernel. Mathlib's ordered derivative list
appends the actual gradient column, before slot deletion/reindex. -/
theorem actual_grad_read {α β:Type} (ρ:ℝ) (x:E) (A:Mat K) (n:ℕ) (u:α→β→Slots (Fin n)→K)
    (i:α) (o:β) (z:W):
    locatedJet (actualGradDiv ρ A) ρ x n (u i o) z =
      divPhysical ρ x (cutRows A u) (cutDirs u) i o z:=by
  unfold locatedJet matrixTensor jetMatrix jet divPhysical cutRows cutDirs actualGradDiv
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append,ColdStartV13.VisitGaussianSplitRule.append_sd]
  rfl

end
end ColdStartV13.SignedAngularPhysicalGradRead
#print axioms ColdStartV13.SignedAngularPhysicalGradRead.actual_grad_read
end


section
-- module fragment DivLayouts
open Set Finset
open ColdStartV13.GaussianSobolev ColdStartV13.ClockMatrixInverse ColdStartV13.ClockProductRows
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.SignedAngularLeafGrade ColdStartV13.SignedAngularJoinLayout
open ColdStartV13.SignedAngularDivSlots ColdStartV13.SignedAngularPhysicalGradRead
open ColdStartV13.SignedAngularTypedDivergenceStep ColdStartV13.VisitGaussianSplitRule
namespace ColdStartV13.SignedAngularDivLayouts
noncomputable section
variable {ι L R:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "K"=>Option Bool×ι
local notation "N"=>Bool×ι

def attachEdge (S:Type) :(S→K)×N↪(S⊕PUnit.{1}→K) where
  toFun p:=Sum.elim p.1 (fun _=>twoCoordinates p.2)
  inj':=by
    intro a b h
    apply Prod.ext
    · funext i
      exact congrFun h (.inl i)
    · exact twoCoordinates.injective (congrFun h (.inr PUnit.unit))

def canonical {S:Type} (e:S≃R⊕L) (i:L→K) (o:R→K):S→K:=Sum.elim o i ∘ e

def outLayout {n:ℕ} (δ:Slots (Fin n)≃R⊕L):(Slots (Fin (n+1)))≃(R⊕PUnit.{1})⊕L:=
  (gradPort n).symm.trans (rightPorts δ)

def inLayout {n:ℕ} (δ:Slots (Fin n)≃R⊕L):(Slots (Fin (n+1)))≃R⊕(L⊕PUnit.{1}):=
  (gradPort n).symm.trans (leftPorts δ)

omit [Fintype ι] [DecidableEq ι] in
theorem port_labels {n:ℕ} (q:Slots (Fin n)→K) (k:N):
    let A:=cutDirs (α:=PUnit.{1}) (β:=PUnit.{1}) (fun _ _=>q) PUnit.unit PUnit.unit
    (fun j:Slots (Fin (n+1))=>match j with
      | .inl (.inl l)=>A l
      | .inl (.inr _)=>q (.inl (.inr PUnit.unit))
      | .inr _=>twoCoordinates k)=
      Sum.elim q (fun _=>twoCoordinates k) ∘ (gradPort n).symm:=by
  intro A
  funext j
  rcases j with (⟨i|r⟩|c)
  · refine Fin.lastCases ?_ (fun i=>?_) i
    · simp [A,cutDirs,gradPort]
    · simp [A,cutDirs,gradPort]
  · cases r
    rfl
  · rfl

omit [Fintype ι] [DecidableEq ι] in
theorem out_canonical {n:ℕ} (δ:Slots (Fin n)≃R⊕L) (i:L→K) (o:R→K) (k:N):
    canonical (outLayout δ) i (attachEdge R (o,k))=
      Sum.elim (canonical δ i o) (fun _=>twoCoordinates k) ∘ (gradPort n).symm:=by
  funext j
  change Sum.elim (Sum.elim o (fun _=>twoCoordinates k)) i
      ((rightPorts δ) ((gradPort n).symm j))=_
  rcases h:(gradPort n).symm j with a|a
  · cases d:δ a <;> simp [rightPorts,placeRight,canonical,h,d,Function.comp_apply]
  · simp [rightPorts,placeRight,h,Function.comp_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem in_canonical {n:ℕ} (δ:Slots (Fin n)≃R⊕L) (i:L→K) (o:R→K) (k:N):
    canonical (inLayout δ) (attachEdge L (i,k)) o=
      Sum.elim (canonical δ i o) (fun _=>twoCoordinates k) ∘ (gradPort n).symm:=by
  funext j
  change Sum.elim o (Sum.elim i (fun _=>twoCoordinates k))
      ((leftPorts δ) ((gradPort n).symm j))=_
  rcases h:(gradPort n).symm j with a|a
  · cases d:δ a <;> simp [leftPorts,canonical,h,d,Function.comp_apply,Equiv.sumAssoc]
  · simp [leftPorts,h,Function.comp_apply,Equiv.sumAssoc]

theorem out_eq {n:ℕ} (A:Mat K) (ρ:ℝ) (x:E) (δ:Slots (Fin n)≃R⊕L) (i:L→K) (o:R→K) (k:N):
    layout (outLayout δ) (locatedJet A ρ x (n+1)) i (attachEdge R (o,k))=
      out (diffPhysical ρ x (cutRows A (canonical δ)) (cutDirs (canonical δ))) i (o,k):=by
  change locatedJet A ρ x (n+1) (canonical (outLayout δ) i (attachEdge R (o,k)))=_
  rw [out_canonical,←port_labels]
  rfl

theorem in_eq {n:ℕ} (A:Mat K) (ρ:ℝ) (x:E) (δ:Slots (Fin n)≃R⊕L) (i:L→K) (o:R→K) (k:N):
    layout (inLayout δ) (locatedJet A ρ x (n+1)) (attachEdge L (i,k)) o=
      inn (diffPhysical ρ x (cutRows A (canonical δ)) (cutDirs (canonical δ))) (i,k) o:=by
  change locatedJet A ρ x (n+1) (canonical (inLayout δ) (attachEdge L (i,k)) o)=_
  rw [in_canonical,←port_labels]
  rfl

end
end ColdStartV13.SignedAngularDivLayouts
#print axioms ColdStartV13.SignedAngularDivLayouts.out_eq
#print axioms ColdStartV13.SignedAngularDivLayouts.in_eq
end


section
-- module fragment DivRemainder
open Set Finset
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.ClockProductRows
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.ClockMatrixInverse
open ColdStartV13.SignedAngularLeafGrade ColdStartV13.SignedAngularJoinLayout
open ColdStartV13.SignedAngularDivSlots ColdStartV13.SignedAngularDivLayouts
open ColdStartV13.SignedAngularPhysicalGradRead ColdStartV13.SignedAngularTypedDivergenceStep
open ColdStartV13.SignedAngularActiveCommutator ColdStartV13.VisitGaussianFixedCenter
namespace ColdStartV13.SignedAngularDivRemainder
noncomputable section
variable {ι L R:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "K"=>Option Bool×ι

theorem inputWord_inl (n:ℕ)(i:Fin n):inputWord n (.inl i)=Fin.castSucc i:=rfl
theorem inputWord_edge (n:ℕ):inputWord n (.inr PUnit.unit)=Fin.last n:=by
  change finSumFinEquiv (.inr (Equiv.ofUnique PUnit.{1} (Fin 1) PUnit.unit))=_
  have he : Equiv.ofUnique PUnit.{1} (Fin 1) PUnit.unit=0:=Subsingleton.elim _ _
  rw [he]
  exact finSumFinEquiv.eq_symm_apply.mp finSumFinEquiv_symm_last.symm

omit [Fintype ι] [DecidableEq ι] in
theorem edgeRead {n:ℕ} (w:Slots (Fin n)→K) (k:Fin (n+1)):
    w ((moveColumn n).symm (.inl ((inputWord n).symm k)))=
      Fin.snoc (α:=fun _=>K) (fun q=>w (.inl (.inl q))) (w (.inr PUnit.unit)) k:=by
  refine Fin.lastCases ?_ (fun j=>?_) k
  · rw [←inputWord_edge,(inputWord n).symm_apply_apply,inputWord_edge]
    simp [moveColumn]
  · rw [←inputWord_inl,(inputWord n).symm_apply_apply,inputWord_inl]
    simp [moveColumn]

omit [Fintype ι] [DecidableEq ι] in
theorem deletion_dir {n:ℕ} (p:Fin (n+1)) (w:Slots (Fin n)→K) (k:Fin n):
    w (deletionPerm n p (.inl (.inl k)))=
      Fin.snoc (α:=fun _=>K) (fun q=>w (.inl (.inl q))) (w (.inr PUnit.unit)) (p.succAbove k):=
  edgeRead w _

omit [Fintype ι] [DecidableEq ι] in
theorem deletion_col {n:ℕ} (p:Fin (n+1)) (w:Slots (Fin n)→K):
    w (deletionPerm n p (.inr PUnit.unit))=
      Fin.snoc (α:=fun _=>K) (fun q=>w (.inl (.inl q))) (w (.inr PUnit.unit)) p:=
  edgeRead w p

theorem deletion_row {n:ℕ} (p:Fin (n+1)):
    deletionPerm n p (.inl (.inr PUnit.unit))=.inl (.inr PUnit.unit):=rfl

/-- The projected correction is the same physical coefficient jet
with a single slot permutation. The active pad makes the formal
center correction identically zero, so none is inserted at the
center even when that label lies on the tested side. -/
theorem remainder_read {n:ℕ} (A:Mat K) (ρ:ℝ) (x:E) (δ:Slots (Fin n)≃R⊕L)
    (hPad:∀(i:K)(k:ι),A i (none,k)=0)
    (p:Fin (n+1)) :
    remPhysical ρ x (cutRows A (canonical δ)) (cutDirs (canonical δ)) p=
      layout ((deletionPerm n p).trans δ) (locatedJet A ρ x n):=by
  funext i o z
  let w:=canonical δ i o
  let r:=w (.inl (.inr PUnit.unit))
  let s:=Fin.snoc (α:=fun _=>K) (fun q:Fin n=>w (.inl (.inl q))) (w (.inr PUnit.unit))
  have hEq:zeroCenter (noiseRow A r)=A r:=by
    funext k
    rcases k with ⟨l,k⟩
    cases l
    · exact (hPad r k).symm
    · rfl
  change scaledDerivatives ρ (List.ofFn (Fin.removeNth p s))
      (zeroCenter (noiseRow A r) (s p)) (pull x z)=
    scaledDerivatives ρ (List.ofFn (fun k:Fin n=>w (deletionPerm n p (.inl (.inl k)))))
      (A (w (deletionPerm n p (.inl (.inr PUnit.unit)))) (w (deletionPerm n p (.inr PUnit.unit)))) (pull x z)
  simp only [hEq,deletion_dir,deletion_col,deletion_row]
  rfl
end
end ColdStartV13.SignedAngularDivRemainder
#print axioms ColdStartV13.SignedAngularDivRemainder.remainder_read
end


section
-- module fragment GradeDiv
open Set Finset
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ClockMatrixInverse ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitGaussianSplitRule
open ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianCarriedOperator
open ColdStartV13.SignedAngularJoinLayout ColdStartV13.SignedAngularLeafGrade ColdStartV13.SignedAngularOperatorRestrict
open ColdStartV13.SignedAngularPhysicalGradRead ColdStartV13.SignedAngularDivLayouts
open ColdStartV13.SignedAngularDivRemainder ColdStartV13.SignedAngularTypedDivergenceStep
open ColdStartV13.SignedAngularDivSlots
open ColdStartV13.SignedAngularGradeProduct ColdStartV13.SignedAngularSumTerms
namespace ColdStartV13.SignedAngularGradeDiv
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "K"=>Option Bool×ι
local notation "N"=>Bool×ι

set_option maxHeartbeats 660000 in
/-- The manuscript's O(L Λ²) single-loss advance for the genuine
full physical gradient of the true two-noise divergence. All
exterior slots and either placement of the Gaussian input are read
from the previous cut grade; the deleted center slot is literally
zero rather than treated as a third Gaussian. -/
theorem grade_div {ρ Λ C:ℝ} (hρ:ρ^2≤1) (hΛ:1≤Λ) (hC:0<C) {L m:ℕ}
    (hLΛ:((2*L:ℕ):ℝ)≤Λ) (x:E) (A:Mat K)
    (hA:Smooth A) (hG:GoodJets A ρ x)
    (hPad:∀(i:K)(k:ι),A i (none,k)=0)
    (HA:Grade ρ Λ L m C A x):
    Grade ρ Λ L (m+1) (22*(L:ℝ)*Λ^2*C) (actualGradDiv ρ A) x:=by
  intro j s hs L₀ R₀ _ _ _ _ _ _ δ
  have : Nonempty (L₀⊕PUnit.{1}):=⟨.inr PUnit.unit⟩
  have : Nonempty (R₀⊕PUnit.{1}):=⟨.inr PUnit.unit⟩
  let T:=cutRows A (canonical δ)
  let d:=cutDirs (ι:=ι) (canonical δ)
  let a:=C*((j+1).factorial:ℝ)*Λ^(j+1)
  let b:=C*(j.factorial:ℝ)*Λ^j
  have ha:0<a:=by dsimp [a];positivity
  have hb:0<b:=by dsimp [b];positivity
  have hout₀:=HA (j+1) (s+1) (by omega) L₀ (R₀⊕PUnit.{1}) (outLayout δ)
  have hout₁:=restrict_complete (Function.Embedding.refl (L₀→K)) (attachEdge R₀) hout₀
  have hout:Complete ρ Λ (s+1) m a (out (diffPhysical ρ x T d)):=by
    have hEq:(fun i o=>layout (outLayout δ) (locatedJet A ρ x (j+1)) i (attachEdge R₀ o))=
        out (diffPhysical ρ x T d):=by
      funext i o
      exact out_eq A ρ x δ i o.1 o.2
    change Complete ρ Λ (s+1) m _ (fun i o=>layout (outLayout δ) (locatedJet A ρ x (j+1)) i (attachEdge R₀ o)) at hout₁
    rw [hEq] at hout₁
    exact hout₁
  have hin₀:=HA (j+1) s (by omega) (L₀⊕PUnit.{1}) R₀ (inLayout δ)
  have hin₁:=restrict_complete (attachEdge L₀) (Function.Embedding.refl (R₀→K)) hin₀
  have hin:Complete ρ Λ s m a (inn (diffPhysical ρ x T d)):=by
    have hEq:(fun i o=>layout (inLayout δ) (locatedJet A ρ x (j+1)) (attachEdge L₀ i) o)=
        inn (diffPhysical ρ x T d):=by
      funext i o
      exact in_eq A ρ x δ i.1 o i.2
    change Complete ρ Λ s m _ (fun i o=>layout (inLayout δ) (locatedJet A ρ x (j+1)) (attachEdge L₀ i) o) at hin₁
    rw [hEq] at hin₁
    exact hin₁
  have hs₀:j+s+2*m≤2*L:=by omega
  have Hcut:AllCuts ρ Λ s m b (locatedJet A ρ x j):=HA j s hs₀
  have hrem(p:Fin (j+1)):Complete ρ Λ s m b (remPhysical ρ x T d p):=by
    let U:(L₀→K)→(R₀→K)→V (Bool×ι)→ℝ:=
      layout ((deletionPerm j p).trans δ) (locatedJet A ρ x j)
    have HU:Complete ρ Λ s m b U:=Hcut L₀ R₀ ((deletionPerm j p).trans δ)
    have HE:remPhysical ρ x T d p=U:=remainder_read A ρ x δ hPad p
    exact (congrArg (fun (f:(L₀→K)→(R₀→K)→V (Bool×ι)→ℝ)=>Complete ρ Λ s m b f) HE).mpr HU
  have hgood₁(i:L₀→K)(o:R₀→K)(k:N):Good (diffPhysical ρ x T d i o k):=by
    change Good (out (diffPhysical ρ x T d) i (o,k))
    rw [←out_eq A ρ x δ i o k]
    exact hG (j+1) (canonical (outLayout δ) i (attachEdge R₀ (o,k)))
  have hgood₂(p:Fin (j+1))(i:L₀→K)(o:R₀→K):Good (remPhysical ρ x T d p i o):=by
    let U:=layout ((deletionPerm j p).trans δ) (locatedJet A ρ x j)
    have HE:remPhysical ρ x T d p=U:=remainder_read A ρ x δ hPad p
    have Hio:remPhysical ρ x T d p i o=U i o:=congrFun (congrFun HE i) o
    exact (congrArg Good Hio).mpr (hG j (canonical ((deletionPerm j p).trans δ) i o))
  have hsmooth(i:L₀→K)(o:R₀→K)(k:N):ContDiff ℝ ∞ (T i o k):=hA _ _
  have H:Complete ρ Λ s (m+1)
        (2*(2*(Λ+(s:ℝ)/Λ)*a+Λ*a)+((j+1:ℕ):ℝ)*b) (divPhysical ρ x T d):=
      typed_step hρ hΛ ha ha hb x T hsmooth d s m hgood₁ hgood₂ hout hin hrem
  have hsΛ:(s:ℝ)≤Λ:=((by exact_mod_cast (show s≤2*L by omega)):(s:ℝ)≤(2*L:ℕ)).trans hLΛ
  have hΛp:0<Λ:=zero_lt_one.trans_le hΛ
  let u:ℝ:=(j+1:ℕ)
  have he:a=u*Λ*b:=by
    dsimp [a,b,u]
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring
  have hu:0≤u:=Nat.cast_nonneg _
  have hule:u≤2*(L:ℝ):=by dsimp [u];exact_mod_cast (show j+1≤2*L by omega)
  have hprop:(s:ℝ)/Λ≤Λ:=((div_le_one hΛp).2 hsΛ).trans hΛ
  have hprop₀:0≤(s:ℝ)/Λ:=div_nonneg (Nat.cast_nonneg _) hΛp.le
  have hOne:1≤Λ^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hΛ) (add_nonneg hΛp.le zero_le_one)]
  have hcap:2*(2*(Λ+(s:ℝ)/Λ)*a+Λ*a)+u*b≤11*Λ^2*u*b:=by
    have H:=mul_le_mul_of_nonneg_right hprop ha.le
    have G:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOne hu) hb.le
    rw [he] at H ⊢
    nlinarith only [H,G]
  have hfinal:11*Λ^2*u*b≤(22*(L:ℝ)*Λ^2*C)*(j.factorial:ℝ)*Λ^j:=by
    have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hule (mul_nonneg (by norm_num:0≤(11:ℝ)) (sq_nonneg Λ))) hb.le
    exact H.trans_eq (by dsimp [b];ring)
  have hE:layout δ (locatedJet (actualGradDiv ρ A) ρ x j)=divPhysical ρ x T d:=by
    funext i o z
    exact actual_grad_read ρ x A j (canonical δ) i o z
  rw [hE]
  exact complete_mono (ι:=Bool×ι) (ρ:=ρ) (s:=s) (m:=m+1)
    (T:=divPhysical ρ x T d) hΛp.le (by positivity) (hcap.trans hfinal) H
end
end ColdStartV13.SignedAngularGradeDiv
#print axioms ColdStartV13.SignedAngularGradeDiv.grade_div
end


section
-- module fragment GradePad
open Set Finset
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ClockMatrixInverse ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.VisitGaussianCarriedOperator
open ColdStartV13.SignedAngularLeafGrade ColdStartV13.SignedAngularJoinLayout
open ColdStartV13.SignedAngularPhysicalGradRead ColdStartV13.SignedAngularGradeDiv
open ColdStartV13.SignedAngularMaskComplete ColdStartV13.SignedAngularOperatorRestrict
open ColdStartV13.SignedAngularGradeProduct
namespace ColdStartV13.SignedAngularGradePad
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "K"=>Option Bool×ι

def padColumns (A:Mat K):Mat K:=fun i j=>if j.1.isSome then A i j else 0

theorem pad_read (A:Mat K) (ρ:ℝ) (x:E) (j:ℕ) (u:Slots (Fin j)→K):
    locatedJet (padColumns A) ρ x j u=
      if (u (.inr PUnit.unit)).1.isSome then locatedJet A ρ x j u else 0:=by
  unfold locatedJet matrixTensor ClockMatrixInverse.jetMatrix ClockProductRows.jet padColumns
  split
  · rfl
  · exact funext fun z=>congrFun (sd_zero ρ _) _

omit [DecidableEq ι] in
theorem pad_smooth (A:Mat K) (hA:Smooth A):Smooth (padColumns A):=by
  intro i j
  unfold padColumns
  split
  · exact hA _ _
  · exact contDiff_const

theorem pad_good {A:Mat K} {ρ:ℝ} {x:E} (hA:GoodJets A ρ x):GoodJets (padColumns A) ρ x:=by
  intro j u
  rw [pad_read]
  split
  · exact hA j u
  · exact good_const 0

omit [DecidableEq ι] in
theorem pad_none (A:Mat K) (i:K) (k:ι):padColumns A i (none,k)=0:=rfl

set_option maxHeartbeats 750000 in
theorem pad_grade {A:Mat K} {ρ Λ C:ℝ} {L m:ℕ} {x:E} (H:Grade ρ Λ L m C A x):
    Grade ρ Λ L m C (padColumns A) x:=by
  intro j s hs L₀ R₀ _ _ _ _ _ _ δ
  let V:(L₀→K)→(R₀→K)→W→ℝ:=layout δ (locatedJet A ρ x j)
  let c:=C*(j.factorial:ℝ)*Λ^j
  have H₀:Complete ρ Λ s m c V:=H j s hs L₀ R₀ δ
  rcases he:δ (.inr PUnit.unit) with r|l
  · have hEq:layout δ (locatedJet (padColumns A) ρ x j)=
        maskOp (fun _=>True) (fun o=>(o r).1.isSome) V:=by
      funext i o z
      unfold layout
      rw [pad_read]
      simp [V,layout,maskOp,he]
    rw [hEq]
    exact mask_complete (ι:=Bool×ι) (α:=L₀→K) (β:=R₀→K) (ρ:=ρ) (Λ:=Λ) (C:=c) (s:=s) (m:=m)
      (T:=V) (fun _=>True) (fun o=>(o r).1.isSome) H₀
  · have hEq:layout δ (locatedJet (padColumns A) ρ x j)=
        maskOp (fun i=>(i l).1.isSome) (fun _=>True) V:=by
      funext i o z
      unfold layout
      rw [pad_read]
      simp [V,layout,maskOp,he]
    rw [hEq]
    exact mask_complete (ι:=Bool×ι) (α:=L₀→K) (β:=R₀→K) (ρ:=ρ) (Λ:=Λ) (C:=c) (s:=s) (m:=m)
      (T:=V) (fun i=>(i l).1.isSome) (fun _=>True) H₀

theorem no_center_in_actual_grad (A:Mat K) (ρ:ℝ):
    actualGradDiv ρ (padColumns A)=actualGradDiv ρ A:=by
  have h:∀i:K,noiseRow (padColumns A) i=noiseRow A i:=by
    intro i
    funext k
    rcases k with ⟨b,j⟩
    rfl
  funext i j y
  simp only [actualGradDiv,h]

/-- The actual Gaussian derivative step is available for arbitrary
augmented coefficient words: zero-padding the center columns is
a projection that cannot enlarge any cut price. -/
theorem grade_div_full {ρ Λ C:ℝ} (hρ:ρ^2≤1) (hΛ:1≤Λ) (hC:0<C) {L m:ℕ}
    (hLΛ:((2*L:ℕ):ℝ)≤Λ) (x:E) (A:Mat K)
    (hA:Smooth A) (hG:GoodJets A ρ x) (HA:Grade ρ Λ L m C A x):
    Grade ρ Λ L (m+1) (22*(L:ℝ)*Λ^2*C) (actualGradDiv ρ A) x:=by
  have H:=grade_div hρ hΛ hC hLΛ x (padColumns A) (pad_smooth A hA)
    (pad_good hG) (pad_none A) (pad_grade HA)
  rwa [no_center_in_actual_grad] at H
end
end ColdStartV13.SignedAngularGradePad
#print axioms ColdStartV13.SignedAngularGradePad.grade_div_full
end

end
