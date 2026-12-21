import ColdStartV13.V13SignedAngularDerivativeTree
import ColdStartV13.V13SignedAngularWeightedProduct
open Finset
open ColdStartV13.SignedAngularDerivativeTree
namespace ColdStartV13.SignedAngularTreePrice
noncomputable section
variable {A:Type*}

def price (atom:A→ℝ) (product integral div:ℝ):SignedAngularDerivativeTree.Tree A→ℝ
  | .atom a=>atom a
  | .product x y=>product*price atom product integral div x*price atom product integral div y
  | .integrate prodCost=>integral*price atom product integral div prodCost
  | .gradDiv prodCost=>div*price atom product integral div prodCost

theorem single_price (a:A→ℝ) {prodCost intCost divCost C:ℝ} (hC:1≤C)
    (ha:∀j,0≤a j ∧ a j≤C)
    (hp:0 ≤ prodCost ∧ prodCost≤C) (hi:0 ≤ intCost ∧ intCost ≤ C) (hd:0≤divCost ∧ divCost≤C) (T:SignedAngularDerivativeTree.Tree A):
    0≤price a prodCost intCost divCost T ∧ price a prodCost intCost divCost T≤C^size T:=by
  have h₀:0≤C:=zero_le_one.trans hC
  induction T with
  | atom t=>simpa [price,size] using ha t
  | product U V hU hV=>
    refine ⟨mul_nonneg (mul_nonneg hp.1 hU.1) hV.1,?_⟩
    change prodCost*price a prodCost intCost divCost U*price a prodCost intCost divCost V≤C^(size U+size V+1)
    calc
      _ ≤ (C*C^size U)*C^size V:=
        mul_le_mul (mul_le_mul hp.2 hU.2 hU.1 h₀) hV.2 hV.1 (by positivity)
      _ = _:=by rw [pow_add,pow_add,pow_one];ring
  | integrate U hU=>
    refine ⟨mul_nonneg hi.1 hU.1,?_⟩
    change intCost*price a prodCost intCost divCost U≤C^(size U+1)
    exact (mul_le_mul hi.2 hU.2 hU.1 h₀).trans_eq (by rw [pow_succ,mul_comm])
  | gradDiv U hU=>
    refine ⟨mul_nonneg hd.1 hU.1,?_⟩
    change divCost*price a prodCost intCost divCost U≤C^(size U+1)
    exact (mul_le_mul hd.2 hU.2 hU.1 h₀).trans_eq (by rw [pow_succ,mul_comm])

/-- If the split-tested weighted induction supplies one common
polynomial price C for the elementary operations, the entire angular
expansion costs only C^{O(k)}, with an explicit linear exponent. -/
theorem tape_price (atoms:A→List (SignedAngularDerivativeTree.Tree A)) (M N:ℕ)
    (hN:∀a,(atoms a).length≤N) (hM:∀a t,t∈atoms a→size t≤1+M)
    (a:A→ℝ) {prodCost intCost divCost C:ℝ} (hC:1≤C) (ha:∀j,0≤a j ∧ a j≤C)
    (hp:0 ≤ prodCost ∧ prodCost≤C) (hi:0 ≤ intCost ∧ intCost ≤ C) (hd:0≤divCost ∧ divCost≤C) (T:SignedAngularDerivativeTree.Tree A) (k:ℕ)
    (hcap:((N*(size T+k*M):ℕ):ℝ)≤C):
    (((tape atoms T k).map (price a prodCost intCost divCost)).sum)≤C^(k+size T+k*M):=by
  let B:=C^(size T+k*M)
  have hB:0≤B:=by dsimp [B]; positivity
  have hOne(U:SignedAngularDerivativeTree.Tree A)(hu:U∈tape atoms T k):price a prodCost intCost divCost U≤B:=
    (single_price a hC ha hp hi hd U).2.trans
      (pow_le_pow_right₀ hC (tape_size atoms M hM T k U hu))
  have hSum(ys:List (SignedAngularDerivativeTree.Tree A))(hy:∀u∈ys,price a prodCost intCost divCost u≤B):
      (ys.map (price a prodCost intCost divCost)).sum≤(ys.length:ℝ)*B:=by
    induction ys with
    | nil=>simp
    | cons u ys ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (add_le_add (hy u List.mem_cons_self) (ih fun v hv=>hy v (List.mem_cons_of_mem u hv))).trans_eq
        (add_comm _ _)
  have ht:((tape atoms T k).length:ℝ)≤C^k:=by
    have hs:((tape atoms T k).length:ℝ)≤((N*(size T+k*M):ℕ):ℝ)^k:=by exact_mod_cast tape_count atoms M N hN hM T k
    exact hs.trans (pow_le_pow_left₀ (by positivity) hcap _)
  exact ((hSum _ hOne).trans (mul_le_mul_of_nonneg_right ht hB)).trans_eq (by dsimp [B];rw [←pow_add,add_assoc])
end
end ColdStartV13.SignedAngularTreePrice
#print axioms ColdStartV13.SignedAngularTreePrice.tape_price


