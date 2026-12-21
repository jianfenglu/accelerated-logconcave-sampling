import ColdStartV13.VisitGaussianLeibniz
namespace ColdStartV13.VisitGaussianCutAction
open MeasureTheory ProbabilityTheory Finset Set
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.VisitGaussianLeibniz
open ColdStartV13.VisitAllGaussianEnergy
open private ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth from ColdStartV13.GaussianSobolevGrowth
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι] {α β:Type} [Fintype α] [Fintype β]
local notation "E"=>V ι

omit [DecidableEq ι] in
theorem reindex {n:ℕ} (b:Fin n→Bool)
    (F:(Fin (picks id b true).length→ι)→(Fin (picks id b false).length→ι)→ℝ):
    (∑ w:Fin n→ι,F (fun i=>w ((picks id b true).get i)) (fun j=>w ((picks id b false).get j)))=
      ∑ u,∑ v,F u v:=by
  let L:=picks (id:Fin n→Fin n) b true
  let R:=picks (id:Fin n→Fin n) b false
  let X:=Fin L.length ⊕ Fin R.length
  let D:X→Fin n:=Sum.elim L.get R.get
  have hp:List.Perm (L++R) (List.ofFn (id:Fin n→Fin n)):=perm id b
  have hD:Function.Surjective D:=by
    intro i
    have hi:=hp.mem_iff.mpr (show i∈List.ofFn id from List.mem_ofFn.mpr ⟨i,rfl⟩)
    rcases List.mem_append.mp hi with hi|hi
    · obtain ⟨j,hj⟩:=List.get_of_mem hi;exact ⟨Sum.inl j,hj⟩
    · obtain ⟨j,hj⟩:=List.get_of_mem hi;exact ⟨Sum.inr j,hj⟩
  have hsize:Fintype.card X=Fintype.card (Fin n):=by simpa [X] using hp.length_eq
  let e:X≃Fin n:=Equiv.ofBijective D ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hD,hsize⟩)
  let g:(Fin n→ι)≃(Fin L.length→ι)×(Fin R.length→ι):=
    (e.symm.arrowCongr (Equiv.refl ι)).trans (Equiv.sumPiEquivProdPi (fun _:X=>ι))
  exact (g.sum_comp (fun p=>F p.1 p.2)).trans (Fintype.sum_prod_type _)

omit [Fintype ι] [DecidableEq ι] in
theorem pick_labels {n:ℕ} (w:Fin n→ι) (b:Fin n→Bool) (s:Bool):
    picks w b s=List.ofFn (fun k=>w ((picks id b s).get k)):=by
  have h:=pick_map w (id:Fin n→Fin n) b s
  apply h.trans
  exact (List.ofFn_getElem_eq_map (picks id b s) w).symm

def act (A:α→β→E→ℝ) (V:α→E→ℝ) (j:β) (z:E):ℝ:=∑ i,A i j z*V i z

def cutTerm (ρ:ℝ) (A:α→β→E→ℝ) (V:α→E→ℝ) {n:ℕ} (b:Fin n→Bool) (w:Fin n→ι) (j:β) (z:E):ℝ:=
  ∑ i,scaledDerivatives ρ (picks w b true) (A i j) z*scaledDerivatives ρ (picks w b false) (V i) z

/-- The input side is the single contracted index; all derivative
slots and all field outputs are jointly on the opposite side. -/
def KernelBound (ρ:ℝ) (A:α→β→E→ℝ) (p:ℕ) (z:E) (C:ℝ):Prop:=
  ∀ m:α→ℝ,(∑ u:Fin p→ι,∑ j:β,(∑ i:α,scaledDerivatives ρ (List.ofFn u) (A i j) z*m i)^2)≤C^2*(∑ i,(m i)^2)

private theorem d_sum (ρ:ℝ) (I:List ι) (F:α→E→ℝ) (hF:∀ i,ContDiff ℝ ∞ (F i)):
    scaledDerivatives ρ I (fun z=>∑ i,F i z)=fun z=>∑ i,scaledDerivatives ρ I (F i) z:=by
  induction I with
  | nil=>rfl
  | cons l I ih=>
    funext z
    change ρ*partialD l (scaledDerivatives ρ I _) z=_
    rw [ih]
    change ρ*fderiv ℝ _ z (basisDir l)=_
    rw [fderiv_fun_sum (u:=univ) (fun i _=>(ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ρ I (hF i)).differentiable (by simp) z),_root_.sum_apply,mul_sum]
    rfl

omit [Fintype β] in
theorem act_cuts (ρ:ℝ) (A:α→β→E→ℝ) (V:α→E→ℝ) (hA:∀ i j,ContDiff ℝ ∞ (A i j))
    (hV:∀ i,ContDiff ℝ ∞ (V i)) {n:ℕ} (w:Fin n→ι) (j:β) (z:E):
    scaledDerivatives ρ (List.ofFn w) (act A V j) z = ∑ b:Fin n→Bool,cutTerm ρ A V b w j z:=by
  unfold act
  rw [d_sum ρ (List.ofFn w) (fun i z=>A i j z*V i z) (fun i=>(hA i j).mul (hV i))]
  simp_rw [mul_cuts ρ _ _ (hA _ j) (hV _) w]
  exact sum_comm

theorem term_point {ρ:ℝ} (A:α→β→E→ℝ) (V:α→E→ℝ) {n:ℕ} (b:Fin n→Bool) (z:E) {C:ℝ}
    (h:KernelBound ρ A (picks id b true).length z C):
    (∑ w:Fin n→ι,∑ j:β,(cutTerm ρ A V b w j z)^2)≤
      C^2*(∑ v:Fin (picks id b false).length→ι,∑ i:α,(scaledDerivatives ρ (List.ofFn v) (V i) z)^2):=by
  let B:=fun (u:Fin (picks id b true).length→ι) (v:Fin (picks id b false).length→ι) (j:β)=>
    ∑ i:α,scaledDerivatives ρ (List.ofFn u) (A i j) z*scaledDerivatives ρ (List.ofFn v) (V i) z
  have he (w:Fin n→ι) (j:β):cutTerm ρ A V b w j z=B (fun k=>w ((picks id b true).get k)) (fun k=>w ((picks id b false).get k)) j:=by
    unfold cutTerm B;rw [pick_labels w b true,pick_labels w b false]
  simp_rw [he]
  rw [reindex b (fun u v=>∑ j:β,(B u v j)^2),sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro v _
  exact h (fun i=>scaledDerivatives ρ (List.ofFn v) (V i) z)
end
end ColdStartV13.VisitGaussianCutAction
#print axioms ColdStartV13.VisitGaussianCutAction.act_cuts
#print axioms ColdStartV13.VisitGaussianCutAction.term_point
