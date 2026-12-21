import ColdStartV13.VisitMeanForceGaussianPairRows

namespace ColdStartV13.VisitMeanForceOriginalPairProjection
open Set Finset MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitMeanForceGaussianPairRows
open scoped BigOperators
noncomputable section
variable {m n k d : ℕ}
local notation "X" => Space d

def column (j : Fin m ↪ (Fin n⊕Fin k)) (u : Fin n→ℝ) (i : Fin m) : ℝ :=
  (j i).elim u (fun _=>0)

theorem gather_left (j : Fin m ↪ (Fin n⊕Fin k)) (z : ArraySpace n d×ArraySpace k d)
    {i : Fin m} {a : Fin n} (h : j i=Sum.inl a) (v : Fin d) :
    gather j z (i,v)=z.1 (a,v) := by
  change (role j (i,v)).elim (fun c=>z.1 c) (fun c=>z.2 c)=_
  simp only [role,h,Sum.elim_inl]

theorem gather_right (j : Fin m ↪ (Fin n⊕Fin k)) (z : ArraySpace n d×ArraySpace k d)
    {i : Fin m} {a : Fin k} (h : j i=Sum.inr a) (v : Fin d) :
    gather j z (i,v)=z.2 (a,v) := by
  change (role j (i,v)).elim (fun c=>z.1 c) (fun c=>z.2 c)=_
  simp only [role,h,Sum.elim_inr]

/-- The actual momentum read after compiling the two physical raw
arrays is exactly the original read in the first Gaussian array.
Retained noise rows from the second array have zero coefficient. -/
theorem read (j : Fin m ↪ (Fin n⊕Fin k)) (e : Fin n ↪ Fin m) (he : ∀a,j (e a)=Sum.inl a)
    (hz : ∀i,i∉Finset.univ.map e→∃a,j i=Sum.inr a)
    (u : Fin n→ℝ) (z : ArraySpace n d×ArraySpace k d) :
    (lift (column j u)).adjoint (gather j z)=(lift u).adjoint z.1 := by
  ext v
  rw [adjoint_apply_coord,adjoint_apply_coord]
  calc
    _=∑ i∈Finset.univ.map e,column j u i*gather j z (i,v) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      obtain ⟨a,ha⟩ := hz i hi
      simp only [column,ha,Sum.elim_inr,zero_mul]
    _=∑ a:Fin n,column j u (e a)*gather j z (e a,v) := Finset.sum_map _ _ _
    _=∑ a:Fin n,u a*z.1 (a,v) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [gather_left j z (he a) v]
      simp only [column,he,Sum.elim_inl]

/-- Physical rank-one replacement commutes with this exact coordinate
pack. This is a pointwise coupling on the native standard pair,
not a mere covariance identity or a chosen coupling of center laws. -/
theorem actual (j : Fin m ↪ (Fin n⊕Fin k)) (e : Fin n ↪ Fin m) (he : ∀a,j (e a)=Sum.inl a)
    (hz : ∀i,i∉Finset.univ.map e→∃a,j i=Sum.inr a)
    (u : Fin n→ℝ) (P : X) (z : ArraySpace n d×ArraySpace k d) :
    gather j (replaceProjection (lift u) P z.1,z.2)=
      replaceProjection (lift (column j u)) P (gather j z) := by
  ext ij
  rcases ij with ⟨i,v⟩
  change gather j (replaceProjection (lift u) P z.1,z.2) (i,v)=
    gather j z (i,v)+lift (column j u)
      (P-(lift (column j u)).adjoint (gather j z)) (i,v)
  rw [read j e he hz u z,lift_apply]
  cases h : j i with
  | inl a =>
    rw [gather_left j _ h v,gather_left j z h v]
    change z.1 (a,v)+lift u (P-(lift u).adjoint z.1) (a,v)=_
    rw [lift_apply]
    simp only [column,h,Sum.elim_inl]
  | inr a =>
    rw [gather_right j _ h v,gather_right j z h v]
    simp only [column,h,Sum.elim_inr,zero_mul,add_zero]

#print axioms actual
end
end ColdStartV13.VisitMeanForceOriginalPairProjection
