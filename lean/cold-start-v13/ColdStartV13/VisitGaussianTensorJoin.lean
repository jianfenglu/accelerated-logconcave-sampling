import ColdStartV13.VisitGaussianCarriedOperator
namespace ColdStartV13.VisitGaussianTensorJoin
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.VisitGaussianMultiplier ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianOperatorAlgebra ColdStartV13.VisitGaussianCarriedOperator
noncomputable section
variable {ι A B C D:Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
local notation "E"=>V ι

/-- The joined slot is an input of P and an output of Q. Both factors may
retain other inputs AND other outputs. -/
def join (P:(A×ι)→C→E→ℝ) (Q:B→(D×ι)→E→ℝ) (x:A×B) (y:C×D) (z:E):ℝ:=
  ∑ k,P (x.1,k) y.1 z*Q x.2 (y.2,k) z

private def eIn (A B τ:Type):((A×B)×τ)≃B×(A×τ) where
  toFun p:=(p.1.2,p.1.1,p.2)
  invFun p:=((p.2.1,p.1),p.2.2)
  left_inv _:=rfl
  right_inv _:=rfl
private def eMid (A K D τ:Type):((A×K)×(D×τ))≃((D×K)×(A×τ)) where
  toFun p:=((p.2.1,p.1.2),(p.1.1,p.2.2))
  invFun p:=((p.2.1,p.1.2),(p.1.1,p.2.2))
  left_inv _:=rfl
  right_inv _:=rfl

/-- At a completely general oriented split, composition of carried operators
on the shared slot charges exactly C_P C_Q and adds derivative losses. There
is no price for any identity factors carried from the other branch. -/
theorem complete_join {ρ Λ a b:ℝ} (s m n:ℕ) (P:(A×ι)→C→E→ℝ) (Q:B→(D×ι)→E→ℝ)
    (hQ:∀ i j,Good (Q i j)) (hP:Complete ρ Λ s m a P) (h:Complete ρ Λ (s+m) n b Q):
    Complete ρ Λ s (m+n) (a*b) (join P Q):=by
  intro τ _ _
  classical
  let F:=lift (D×τ) P
  let G:=reindex (eIn A B τ) (eMid A ι D τ) (lift (A×τ) Q)
  let e:=Equiv.prodAssoc C D τ
  have HG:Operator ρ Λ (s+m) n b G:=reindex_operator _ _ (h (A×τ))
  have HF:Operator ρ Λ s m a F:=hP (D×τ)
  have gGood (i:(A×B)×τ) (j:(A×ι)×(D×τ)):Good (G i j):=lift_good Q hQ _ _
  have H:=compose_op F G gGood HF HG
  have H':=reindex_operator (Equiv.refl ((A×B)×τ)) e H
  have he:reindex (Equiv.refl ((A×B)×τ)) e (compose F G)=lift τ (join P Q):=by
    funext x y z
    rcases x with ⟨⟨i,j⟩,u⟩;rcases y with ⟨⟨k,l⟩,v⟩
    change (∑ p:(A×ι)×(D×τ), F p (k,l,v) z*G ((i,j),u) p z)=_
    calc
      _ = ∑ p:A×ι,P p k z*G ((i,j),u) (p,l,v) z:=by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl;intro p _
        rw [sum_eq_single (l,v)]
        · simp [F,lift]
        · intro t _ ht;simp [F,lift,ht]
        · simp
      _ = _:=by
        rw [Fintype.sum_prod_type]
        by_cases hv:u=v
        · subst v
          rw [sum_eq_single i]
          · simp [G,reindex,eMid,eIn,lift,join]
          · intro i' _ hi
            simp [G,reindex,eMid,eIn,lift,Ne.symm hi]
          · simp
        · simp [G,reindex,eMid,eIn,lift,hv]

  exact he ▸ H'

end
end ColdStartV13.VisitGaussianTensorJoin
#print axioms ColdStartV13.VisitGaussianTensorJoin.complete_join
