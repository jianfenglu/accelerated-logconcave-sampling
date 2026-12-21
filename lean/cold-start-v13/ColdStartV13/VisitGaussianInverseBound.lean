import ColdStartV13.VisitGaussianInverseSlots
namespace ColdStartV13.VisitGaussianInverseBound
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockProductRows ColdStartV13.ClockInverseAllocation ColdStartV13.ClockMatrixInverse ColdStartV13.ClockMatrixEndpoint
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStars
open ColdStartV13.ImplicitRowTensorSums ColdStartV13.CumulantMajorant ColdStartV13.VisitGaussianInverseSlots
open private ColdStartV13.ClockMatrixInverse.pow_excess from ColdStartV13.ClockMatrixInverse
noncomputable section
variable {ι D:Type} [Fintype ι] [DecidableEq ι] [Fintype D]
local notation "E"=>V ι

omit [DecidableEq ι] in
theorem split_list {α:Type} (l:List α) (T:α→(D→ι)→ι→ι→ℝ) (c:α→ℝ) (h:∀ a∈l,Split (T a) (c a)):
    Split (fun d i j=>(l.map (fun k=>T k d i j)).sum) (l.map c).sum:=by
  induction l with
  | nil=>
    intro p hp hn x y
    simp [action,flatten,matrixTensor]
  | cons k l ih=>
    let F:=fun b:Bool=>if b then matrixTensor (T k) else matrixTensor (fun d i j=>(l.map (fun h=>T h d i j)).sum)
    let K:=fun b:Bool=>if b then c k else (l.map c).sum
    have hF:∀ b,allSplits (F b) (K b):=by
      intro b;cases b
      · exact ih (fun a ha=>h a (List.mem_cons_of_mem _ ha))
      · exact h k List.mem_cons_self
    have H:=allSplits_linearCombination (fun _:Bool=>1) K F hF
    have he:linearCombination (fun _:Bool=>1) F=matrixTensor (fun d i j=>((k::l).map (fun a=>T a d i j)).sum):=by
      funext z;simp [linearCombination,F,matrixTensor]
    rw [he] at H
    simpa [Split,K,Fintype.sum_bool,add_comm] using H

omit [DecidableEq ι] in
theorem split_negative {T:(D→ι)→ι→ι→ℝ} {c:ℝ} (h:Split T c):Split (fun d i j=>-T d i j) c:=by
  have H:=allSplits_linearCombination (fun _:PUnit.{1}=>-1) (fun _=>c) (fun _=>matrixTensor T) (fun _=>h)
  have he:linearCombination (fun _:PUnit.{1}=>-1) (fun _=>matrixTensor T)=matrixTensor (fun d i j=>-T d i j):=by
    funext z;simp [linearCombination,matrixTensor]
  rw [he] at H
  simpa [Split] using H

theorem rest (ρ:ℝ) (x:E) (A B:Mat ι) (n:ℕ) {M G u L q:ℝ}
    (hM:0≤M) (hG:0≤G) (hL:0<L) (hu:0<u) (huq:L*q=u)
    (hA:∀ j,0<j→j≤n→Split (jetMatrix ρ x A j) (M*u^j))
    (hB:∀ j,j<n→Split (jetMatrix ρ x B j) (G*L^j)):
    Split (Rest ρ x A B n) (G*M*L^n*((1+q)^n-1)):=by
  have h (p:Allocation ι n) (hp:p∈someLeft n):Split (matTerm ρ x A B p) ((G*M*L^n)*q^p.left):=by
    have hy:=p.length_eq;have hpos:=someLeft_mem hp
    have he:(M*u^p.left)*(G*L^p.right)=(G*M*L^n)*q^p.left:=by
      rw [←huq,mul_pow,show L^n=L^p.left*L^p.right by rw [←pow_add,hy]];ring
    rw [←he]
    exact term_bound ρ x A B p (List.mem_filter.mp hp).1 (by positivity) (by positivity) (hA _ hpos (by omega)) (hB _ (by omega))
  have H:=split_list (someLeft n) (matTerm ρ x A B) (fun p=>(G*M*L^n)*q^p.left) h
  rw [List.sum_map_mul_left,someLeft_weight] at H;exact H

/-- A genuine matrix inverse preserves a polynomial-in-N spatial derivative base
across ALL slots (not just its two matrix endpoints). The only input concerning the
inverse is its order-zero estimate and smoothness; no positive order is postulated. -/
theorem inverse_all_splits (ρ:ℝ) (x:E) (A B:Mat ι) (hA:Smooth A) (hB:Smooth B)
    (hAB:matProduct A B=ClockMatrixInverse.Id) (hBA:matProduct B A=ClockMatrixInverse.Id) (N:ℕ) {M G u:ℝ} (hM:0≤M) (hG:0≤G) (hu:0<u)
    (h0:Split (jetMatrix ρ x B 0) G) (hAjet:∀ j,0<j→j≤N→Split (jetMatrix ρ x A j) (M*u^j)):
    ∀ n≤N,Split (jetMatrix ρ x B n) (G*(2*u*((N:ℝ)+1)*(1+G*M))^n):=by
  let L:=2*u*((N:ℝ)+1)*(1+G*M)
  let q:=u/L
  have hL:0<L:=by dsimp [L];positivity
  have hq:0≤q:=div_nonneg hu.le hL.le
  have huq:L*q=u:=by dsimp [q];field_simp
  intro n hn
  change Split (jetMatrix ρ x B n) (G*L^n)
  induction n using Nat.strong_induction_on with
  | h n ih=>
    cases n with
    | zero=>simpa using h0
    | succ n=>
      have hN':((n+1:ℕ):ℝ)≤N:=by exact_mod_cast hn
      have hGm:0≤G*M:=mul_nonneg hG hM
      have hnq:(((n+1:ℕ):ℝ))*q≤1:=by
        dsimp [q];rw [←mul_div_assoc,div_le_one hL]
        have h0':(((n+1:ℕ):ℝ))*u≤((N:ℝ)+1)*u:=mul_le_mul_of_nonneg_right (by linarith only [hN']) hu.le
        have h1':=mul_nonneg hGm (mul_nonneg (show 0≤(N:ℝ)+1 by positivity) hu.le)
        dsimp [L];nlinarith only [h0',h1',mul_nonneg (show 0≤(N:ℝ)+1 by positivity) hu.le]
      have hsmall:G*M*((1+q)^(n+1)-1)≤1:=by
        refine (mul_le_mul_of_nonneg_left (ColdStartV13.ClockMatrixInverse.pow_excess hq hnq) hGm).trans ?_
        dsimp [q]
        rw [show G*M*(2*(((n+1:ℕ):ℝ)*(u/L)))=(G*M*2*(((n+1:ℕ):ℝ))*u)/L by ring,div_le_one hL]
        have h0':=mul_le_mul_of_nonneg_left hN' (show 0≤G*M*2*u by positivity)
        dsimp [L];nlinarith only [h0',mul_nonneg hGm hu.le,mul_nonneg hu.le (show 0≤(N:ℝ)+1 by positivity)]
      let c:=G*M*L^(n+1)*((1+q)^(n+1)-1)
      have hr:Split (Rest ρ x A B (n+1)) c:=rest ρ x A B _ hM hG hL hu huq (fun j hj h=>hAjet j hj (h.trans hn)) (fun j hj=>ih j hj (hj.le.trans hn))
      have hc:0≤c:=by
        dsimp [c];have hp:1≤(1+q)^(n+1):=one_le_pow₀ (by linarith only [hq]);positivity
      let e:Fin 0⊕Fin (n+1)≃Fin (n+1):=Equiv.emptySum _ _
      have hm:=split_negative (split_relabel e (split_product hG hc h0 hr))
      have H:Split (jetMatrix ρ x B (n+1)) (G*c):=by
        rw [inverse_recursion ρ x A B hA hB hAB hBA (n+1) (by omega)]
        convert hm using 1
        funext d i j
        unfold reindex product e
        congr 1
      have h1:=mul_le_mul_of_nonneg_right hsmall (show 0≤G*L^(n+1) by positivity)
      have hcap:G*c≤G*L^(n+1):=by dsimp [c];nlinarith only [h1]
      intro p hp hm a b;exact (H p hp hm a b).trans (by gcongr)
end
end ColdStartV13.VisitGaussianInverseBound
#print axioms ColdStartV13.VisitGaussianInverseBound.inverse_all_splits
