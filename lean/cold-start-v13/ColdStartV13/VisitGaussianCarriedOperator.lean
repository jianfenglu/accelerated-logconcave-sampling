import ColdStartV13.VisitGaussianTensorSplits
namespace ColdStartV13.VisitGaussianCarriedOperator
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianMultiplier ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianOperatorAlgebra
open ColdStartV13.VisitGaussianPhysicalOutput ColdStartV13.VisitGaussianTensorSplits
open private ColdStartV13.VisitGaussianOutputPrice.sd_const from ColdStartV13.VisitGaussianOutputPrice
open scoped ContDiff
noncomputable section
variable {ι α β γ σ τ:Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [Fintype τ]
local notation "E"=>V ι

def lift (τ:Type) [DecidableEq τ] (T:α→β→E→ℝ) (i:α×τ) (j:β×τ):E→ℝ:=
  if i.2=j.2 then T i.1 j.1 else fun _=>0
def Complete (ρ Λ:ℝ) (s m:ℕ) (C:ℝ) (T:α→β→E→ℝ):Prop:=
  ∀ (τ:Type) [Fintype τ] [DecidableEq τ],Operator ρ Λ s m C (lift τ T)

omit [Fintype α] [Fintype β] [Fintype τ] in
theorem lift_good [DecidableEq τ] (T:α→β→E→ℝ) (hT:∀ i j,Good (T i j)) (i:α×τ) (j:β×τ):Good (lift τ T i j):=by
  unfold lift;split <;> first | exact hT _ _ | exact good_const _

private theorem sd_zero (ρ:ℝ) (I:List ι):scaledDerivatives ρ I (fun _:E=>0)=fun _=>0:=by
  rw [ColdStartV13.VisitGaussianOutputPrice.sd_const];simp
omit [DecidableEq ι] [Fintype β] in
private theorem act_lift [DecidableEq τ] (T:α→β→E→ℝ) (V:α×τ→E→ℝ) (j:β) (t:τ) (z:E):
    act (lift τ T) V (j,t) z=act T (fun i=>V (i,t)) j z:=by
  unfold act
  simp [Fintype.sum_prod_type,lift,ite_apply,ite_mul]

/-- Adjoining an arbitrary carried identity retains the identical deterministic
split constant at every derivative degree; C never includes its cardinality. -/
theorem lift_kernel [DecidableEq τ] (ρ:ℝ) (A:α→β→E→ℝ) (p:ℕ) (z:E) {C:ℝ}
    (h:KernelBound ρ A p z C):KernelBound ρ (lift τ A) p z C:=by
  intro m
  have he (w:Fin p→ι) (j:β) (t:τ):
      (∑ i:α×τ,scaledDerivatives ρ (List.ofFn w) (lift τ A i (j,t)) z*m i)=
      ∑ i,scaledDerivatives ρ (List.ofFn w) (A i j) z*m (i,t):=by
    rw [Fintype.sum_prod_type];apply sum_congr rfl;intro i _
    rw [sum_eq_single t]
    · simp [lift]
    · intro y _ hy;simp [lift,hy,sd_zero]
    · simp
  simp only [Fintype.sum_prod_type,he]
  have hh:=sum_le_sum (s:=univ) (fun t _=>h (fun i=>m (i,t)))
  calc _ = ∑ t:τ,∑ w:Fin p→ι,∑ j:β,(∑ i,scaledDerivatives ρ (List.ofFn w) (A i j) z*m (i,t))^2:=by
              rw [sum_comm (s:=univ) (t:=univ) (f:=fun t (w:Fin p→ι)=>∑ j:β,(∑ i,scaledDerivatives ρ (List.ofFn w) (A i j) z*m (i,t))^2)]
              exact sum_congr rfl (fun _ _=>sum_comm)
       _ ≤ ∑ t:τ,C^2*∑ i,(m (i,t))^2:=hh
       _ = _:=by rw [←mul_sum,sum_comm]

theorem base_complete {ρ C D Λ:ℝ} (hC:0<C) (hD:0<D) (hΛ:0<Λ) (A:α→β→E→ℝ) (hA:∀ i j,Good (A i j))
    (s:ℕ) (hs:2*(s:ℝ)*D≤Λ) (H:∀ p≤s,∀ z,KernelBound ρ A p z (C*D^p)):
    Complete ρ Λ s 0 (2*C) A:=by
  intro τ _ _
  exact base hC hD hΛ (lift τ A) (lift_good A hA) s hs (fun p hp z=>lift_kernel ρ A p z (H p hp z))

def reindex {α' β':Type} (e:α'≃α) (d:β'≃β) (A:α→β→E→ℝ) :α'→β'→E→ℝ:=fun i j=>A (e i) (d j)
private theorem family_reindex {α':Type} [Fintype α'] (e:α'≃α) (ρ:ℝ) (n:ℕ) (V:α→E→ℝ):
    familyEnergy ρ n (V ∘ e)=familyEnergy ρ n V:=by
  unfold familyEnergy;apply sum_congr rfl;intro w _
  exact e.sum_comp (fun i=>ColdStartV13.VisitAllGaussianEnergy.price (scaledDerivatives ρ (List.ofFn w) (V i)))
theorem reindex_operator {α' β':Type} [Fintype α'] [Fintype β'] (e:α'≃α) (d:β'≃β)
    {ρ Λ C:ℝ} {s m:ℕ} {A:α→β→E→ℝ} (H:Operator ρ Λ s m C A):
    Operator ρ Λ s m C (reindex e d A):=by
  intro V hV M hM hB
  let V':=V ∘ e.symm
  have hV':∀ i,Good (V' i):=fun i=>hV _
  have hB':Budget ρ Λ (s+m) M V':=fun n hn=>(family_reindex e.symm ρ n V).trans_le (hB n hn)
  have h:=H V' hV' M hM hB'
  have he:act (reindex e d A) V=(act A V') ∘ d:=by
    funext j z
    change (∑ i',A (e i') (d j) z*V i' z)=∑ i,A i (d j) z*V (e.symm i) z
    simpa only [Equiv.symm_apply_apply] using e.sum_comp (fun i=>A i (d j) z*V (e.symm i) z)
  intro n hn
  rw [he,family_reindex];exact h n hn

end
end ColdStartV13.VisitGaussianCarriedOperator
#print axioms ColdStartV13.VisitGaussianCarriedOperator.base_complete
#print axioms ColdStartV13.VisitGaussianCarriedOperator.reindex_operator
