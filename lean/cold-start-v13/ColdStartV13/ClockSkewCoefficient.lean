import ColdStartV13.ClockMatrixEndpoint

/-! The off-diagonal Gaussian skew block preserves endpoint tested
norms. Its two output blocks are orthogonal, so no √2 is lost. -/
namespace ColdStartV13.ClockSkewCoefficient
open Finset ColdStartV13.CumulantMajorant ColdStartV13.ClockMatrixEndpoint
noncomputable section
variable {I D : Type*} [Fintype I] [Fintype D]

def skewBlock (T : D→I→I→ℝ) (x : D) : I⊕I→I⊕I→ℝ
  | .inl i,.inr j => T x i j
  | .inr i,.inl j => -T x j i
  | _,_ => 0

omit [Fintype I] [Fintype D] in
theorem skewBlock_antisymm (T : D→I→I→ℝ) (x : D) (i j : I⊕I) :
    skewBlock T x i j = -skewBlock T x j i := by cases i <;> cases j <;> simp [skewBlock]

private theorem skewBlock_inputRow {T : D→I→I→ℝ} {c : ℝ} (hc : 0≤c) (hT : Both T c) :
    splitBound (inputRows (skewBlock T)) c := by
  apply splitBound_of_energyBound hc
  intro x
  let L := x ∘ Sum.inl
  let R := x ∘ Sum.inr
  have hL := energyBound_of_splitBound hc hT.2 L
  have hR := energyBound_of_splitBound hc hT.1 R
  have he₁ (p : D) (i : I) : action (inputRows (skewBlock T)) x (p,.inl i) =
      action (inputRows T) R (p,i) := by
    simp [action,inputRows,skewBlock,Fintype.sum_sum_type,R]
  have he₂ (p : D) (i : I) : action (inputRows (skewBlock T)) x (p,.inr i) =
      -action (outputRows T) L (p,i) := by
    simp [action,inputRows,skewBlock,Fintype.sum_sum_type,L,outputRows,neg_mul,sum_neg_distrib]
  unfold energy at hL hR ⊢
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,he₁,he₂,neg_sq] at hL hR ⊢
  rw [sum_add_distrib,mul_add,add_comm]
  exact add_le_add hL hR

/-- Exact split transfer to the physical off-diagonal skew matrix. -/
theorem skewBlock_endpoints {T : D→I→I→ℝ} {c : ℝ}
    (hc : 0≤c) (hT : Both T c) :
    Both (skewBlock T) c := by
  have h := skewBlock_inputRow hc hT
  refine ⟨h,?_⟩
  have hB : Both (skewBlock T) c := by
    -- Testing the transpose introduces only a sign, via the same one endpoint bound.
    refine ⟨h,?_⟩
    intro x y
    have he (p : D×(I⊕I)) j :
        outputRows (skewBlock T) p j = -inputRows (skewBlock T) p j :=
      skewBlock_antisymm T p.1 j p.2
    rw [show outputRows (skewBlock T) = fun p j=> -inputRows (skewBlock T) p j from funext (fun p=>funext (he p))]
    have he' (p : D×(I⊕I)) :
      action (fun p j=> -inputRows (skewBlock T) p j) y p =
        -action (inputRows (skewBlock T)) y p := by
      unfold action
      simp only [neg_mul,sum_neg_distrib]
    simp_rw [he',mul_neg,sum_neg_distrib,abs_neg]
    exact h x y
  exact hB.2


private theorem input_supported_extension {E : Type*} [Fintype E]
    (e : D ↪ E) {T : D→I→I→ℝ} {H : E→I→I→ℝ} {c : ℝ} (hc : 0≤c)
    (hIn : ∀ d i j,H (e d) i j=T d i j)
    (hOut : ∀ d, d∉Set.range e → ∀ i j,H d i j=0)
    (hT : splitBound (inputRows T) c) :
    splitBound (inputRows H) c := by
  classical
  apply splitBound_of_energyBound hc
  intro x
  let e' : D×I ↪ E×I :=
    { toFun := fun p => (e p.1,p.2)
      inj' := fun p q h=>Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun p : E×I => p.2) h) }
  have hZ (p : E×I) (hp : p∉(univ : Finset (D×I)).map e') :
      action (inputRows H) x p=0 := by
    have hn : p.1∉Set.range e := by
      rintro ⟨d,hd⟩
      exact hp (mem_map.mpr ⟨(d,p.2),mem_univ _,Prod.ext hd rfl⟩)
    simp [action,inputRows,hOut p.1 hn]
  have hZ' (p : D×I) : action (inputRows H) x (e' p)=action (inputRows T) x p := by
    change (∑ j,H (e p.1) p.2 j*x j) = ∑ j,T p.1 p.2 j*x j
    simp only [hIn]
  have he : energy (action (inputRows H) x)=energy (action (inputRows T) x) := by
    unfold energy
    rw [← sum_subset (subset_univ ((univ : Finset (D×I)).map e'))
      (fun p _ hp=> by rw [hZ p hp]; norm_num)]
    rw [sum_map]
    exact sum_congr rfl (fun p _ => congrArg (fun v : ℝ=>v^2) (hZ' p))
  rw [he]
  exact energyBound_of_splitBound hc hT x

/-- Carrying extra Gaussian coordinate labels does not increase
either tested endpoint norm if all derivative words using these
labels vanish, as they do for the spare variable of the clock. -/
theorem supported_extension {E : Type*} [Fintype E]
    (e : D ↪ E) {T : D→I→I→ℝ} {H : E→I→I→ℝ} {c : ℝ} (hc : 0≤c)
    (hIn : ∀ d i j,H (e d) i j=T d i j)
    (hOut : ∀ d, d∉Set.range e → ∀ i j,H d i j=0) (hT : Both T c) :
    Both H c := by
  refine ⟨input_supported_extension e hc hIn hOut hT.1,?_⟩
  exact input_supported_extension e hc
    (T:=transpose T) (H:=transpose H)
    (fun d i j=>hIn d j i) (fun d hd i j=>hOut d hd j i) hT.2

end
end ColdStartV13.ClockSkewCoefficient
#print axioms ColdStartV13.ClockSkewCoefficient.skewBlock_endpoints
#print axioms ColdStartV13.ClockSkewCoefficient.supported_extension
