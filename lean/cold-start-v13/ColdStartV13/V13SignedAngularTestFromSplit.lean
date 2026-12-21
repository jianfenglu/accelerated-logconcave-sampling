import ColdStartV13.V13SignedAngularLinearTest
import ColdStartV13.ImplicitRowStars
open Set Finset
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStars
open private ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq from ColdStartV13.ImplicitRowTensorSlots
open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots
namespace ColdStartV13.SignedAngularTestFromSplit
noncomputable section
variable {S K:Type*} [Fintype S] [Fintype K] [Nontrivial S]

/-- In the H=aI reference, any arrangement of at least two slots
already contains the exact rectangular split of a test slot from
the remaining Hilbert-Schmidt output. Hence the ordinary every-split
cap gives all Euclidean tested caps with the SAME constant. -/
theorem tests_from_splits (T:Tensor S K) {c:ℝ} (hc:0≤c)
    (h:allSplits T c):
    allTests T (fun _ v=>Real.sqrt (energy v)) c :=by
  classical
  intro i w
  let p : S→Prop:=fun s=>s≠i
  let A:=Subtype p→K
  let B:={s:S // ¬p s}
  let _ : Unique B:=
    ⟨⟨i,by simp [p]⟩,fun v=>Subtype.ext (by have h:=v.property; simpa [p] using h)⟩
  let e:K≃(B→K):=(Equiv.funUnique _ _).symm
  have hA:∃ s,p s:=exists_ne i
  have hB:∃ s,¬p s:=⟨i,by simp [p]⟩
  have hh:=h p hA hB
  have hs:splitBound (flatten T p) c:=
    (ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq (Fintype.ofFinite _) inferInstance
      (Fintype.ofFinite _) inferInstance _ _).mp hh
  let M:=fun (u:A)(k:K)=>flatten T p u (e k)
  have hM:splitBound M c:=splitBound_reindex hs (Equiv.refl _) e
  have hm:energy (action M w)≤c^2*energy w:=energyBound_of_splitBound hc hM w
  have he:testAt T i w=action M w:=by
    funext z
    unfold testAt action M flatten
    apply sum_congr rfl
    intro k _
    rw [mul_comm (w k)]
    congr 2
    funext j
    by_cases hj:j=i
    · subst j
      simp [p,e,Equiv.funUnique]
    · simp [p,hj]
  rw [he,hsNorm,ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm,
    ←Real.sqrt_sq hc,←Real.sqrt_mul (sq_nonneg c)]
  exact Real.sqrt_le_sqrt hm
end
end ColdStartV13.SignedAngularTestFromSplit
#print axioms ColdStartV13.SignedAngularTestFromSplit.tests_from_splits

