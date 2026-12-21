import ColdStartV13.ClockMatrixEndpoint
import ColdStartV13.ClockInverseAllocation
import Mathlib.Analysis.Complex.Exponential

/-! Exact differentiated inverse equation, retaining only the
allocations with at least one derivative on the original matrix. -/
namespace ColdStartV13.ClockMatrixInverse
open Finset ColdStartV13.CumulantMajorant
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockProductRows ColdStartV13.ClockMatrixEndpoint
open ColdStartV13.ClockInverseAllocation
open private ColdStartV13.ClockProductRows.term_eval_sum from ColdStartV13.ClockProductRows
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "sm∞" => ((⊤ : ENat) : WithTop ENat)

def Mat (ι : Type*) [Fintype ι] := ι→ι→V ι→ℝ

def jetMatrix (ρ : ℝ) (x : V ι) (F : Mat ι) (n : ℕ) : (Fin n→ι)→ι→ι→ℝ :=
  fun d i j=>jet ρ d (F i j) x

def Smooth (F : Mat ι) : Prop := ∀ i j,ContDiff ℝ sm∞ (F i j)

def matProduct (A B : Mat ι) : Mat ι :=
  fun i j => contracted (A i) B j

/-- Every scalar matrix derivative coefficient is the sum of exact
noncommutative product terms over the ordered allocations. -/
def matTerm (ρ : ℝ) (x : V ι) (A B : Mat ι) {n : ℕ} (p : Allocation ι n) :
    (Fin n→ι)→ι→ι→ℝ :=
  fun d i j => contractedTerm ρ d (A i) B j p x

theorem matTerm_eq (ρ : ℝ) (x : V ι) (A B : Mat ι) {n : ℕ} (p : Allocation ι n) :
    matTerm ρ x A B p = fun d=>bankGraded (jetMatrix ρ x A p.left) (jetMatrix ρ x B p.right) (p.split d) := by
  funext d i j
  simp [matTerm,contractedTerm,term,bankGraded,jetMatrix]

theorem matTerm_bound (ρ : ℝ) (x : V ι) (A B : Mat ι) {n : ℕ} (p : Allocation ι n) {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hA : Both (jetMatrix ρ x A p.left) a)
    (hB : Both (jetMatrix ρ x B p.right) b) :
    Both (matTerm ρ x A B p) (a*b) := by
  rw [matTerm_eq]
  exact (hA.product ha hb hB).reindex p.split

theorem jetMatrix_mul (ρ : ℝ) (x : V ι) (A B : Mat ι)
    (hA : Smooth A) (hB : Smooth B) (n : ℕ) :
    jetMatrix ρ x (matProduct A B) n =
      fun d i j => ((allocations n).map (fun p=>matTerm ρ x A B p d i j)).sum := by
  funext d i j
  have h := congrFun (contracted_jet ρ n d (A i) B (hA i) hB j) x
  rw [ColdStartV13.ClockProductRows.term_eval_sum] at h
  exact h

theorem noLeft_term (ρ : ℝ) (x : V ι) (A B : Mat ι) (n : ℕ) :
    matTerm ρ x A B (noLeft n) =
      fun d i j => ∑ k,A i k x*jetMatrix ρ x B n d k j := by
  funext d i j
  unfold matTerm contractedTerm term jetMatrix jet
  simp only [noLeft_left_word,noLeft_right_word,scaledDerivatives,Pi.mul_apply]

private theorem pos_jet_const (ρ : ℝ) {n : ℕ} (hn : 0<n) (d : Fin n→ι) (c : ℝ) :
    jet ρ d (fun _=>c)=0 := by
  cases n with
  | zero => omega
  | succ n =>
    change scaledDerivatives ρ (List.ofFn d) (fun _=>c)=_
    rw [List.ofFn_succ]
    have hh (l : List ι) : scaledDerivatives ρ l (fun _=>c)=fun _=>if l=[] then c else 0 := by
      induction l with
      | nil => rfl
      | cons k l ih =>
        funext y
        simp only [scaledDerivatives,List.cons_ne_nil,ite_false,ih]
        by_cases h : l=[] <;> simp [partialD,h]
    rw [hh]
    simp only [List.cons_ne_nil,ite_false]
    rfl

def Rest (ρ : ℝ) (x : V ι) (A B : Mat ι) (n : ℕ) : (Fin n→ι)→ι→ι→ℝ :=
  fun d i j => ((someLeft n).map fun p=>matTerm ρ x A B p d i j).sum

def Id : Mat ι := fun i j _=>if i=j then 1 else 0

/-- For n>0, all-right part of the differentiated matrix identity
is exactly minus the sum of the remaining ordered allocations. -/
theorem inverse_recursion (ρ : ℝ) (x : V ι) (A B : Mat ι)
    (hA : Smooth A) (hB : Smooth B) (hAB : matProduct A B=Id) (hBA : matProduct B A=Id)
    (n : ℕ) (hn : 0<n) :
    jetMatrix ρ x B n =
      fun d i j => -∑ k,B i k x*Rest ρ x A B n d k j := by
  have hg : jetMatrix ρ x (matProduct A B) n = 0 := by
    rw [hAB]
    funext d i j
    unfold jetMatrix Id
    have h := congrFun (pos_jet_const ρ hn d (if i=j then 1 else 0)) x
    exact h
  have hZ (d : Fin n→ι) (i j : ι) :
      (∑ k,A i k x*jetMatrix ρ x B n d k j) = -Rest ρ x A B n d i j := by
    have h := congrFun (congrFun (congrFun ((jetMatrix_mul ρ x A B hA hB n).symm.trans hg) d) i) j
    change ((allocations n).map (fun p=>matTerm ρ x A B p d i j)).sum=0 at h
    rw [allocations_split_sum,noLeft_term] at h
    exact eq_neg_of_add_eq_zero_left h
  funext d i j
  have hOne (k : ι) : (∑ k',B i k' x*A k' k x)=(if i=k then 1 else 0) := by
    have h := congrFun (congrFun (congrFun hBA i) k) x
    exact h
  calc
    _ = ∑ k, (∑ k',B i k' x*A k' k x)*jetMatrix ρ x B n d k j := by simp [hOne]
    _ = ∑ k',B i k' x*(∑ k,A k' k x*jetMatrix ρ x B n d k j) := by
      simp_rw [sum_mul,mul_sum,mul_assoc]
      exact sum_comm
    _ = _ := by simp only [hZ,mul_neg,sum_neg_distrib]


def baseDerivEquiv (n : ℕ) : (Fin n→ι) ≃ (Fin 0→ι)×(Fin n→ι) where
  toFun d := (Fin.elim0,d)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv _d := Prod.ext (Subsingleton.elim _ _) rfl

theorem rest_bound (ρ : ℝ) (x : V ι) (A B : Mat ι) (n : ℕ) {M G u L q : ℝ}
    (hM : 0≤M) (hG : 0≤G) (hL : 0<L) (hu : 0<u) (_hq : 0≤q)
    (huq : L*q=u)
    (hA : ∀ j,0<j → j≤n → Both (jetMatrix ρ x A j) (M*u^j))
    (hB : ∀ j,j<n → Both (jetMatrix ρ x B j) (G*L^j)) :
    Both (Rest ρ x A B n) (G*M*L^n*((1+q)^n-1)) := by
  have h (p : Allocation ι n) (hp : p∈someLeft n) :
      Both (matTerm ρ x A B p) ((G*M*L^n)*q^p.left) := by
    have hP := p.length_eq
    have hpos := someLeft_mem hp
    have he : (M*u^p.left)*(G*L^p.right) = (G*M*L^n)*q^p.left := by
      rw [← huq,mul_pow,show L^n=L^p.left*L^p.right by rw [← pow_add,hP]]
      ring
    rw [← he]
    exact matTerm_bound ρ x A B p (by positivity) (by positivity)
      (hA _ hpos (by omega)) (hB _ (by omega))
  have H := Both.listSum (someLeft n) (matTerm ρ x A B)
    (fun p=>(G*M*L^n)*q^p.left) h
  rw [List.sum_map_mul_left,someLeft_weight] at H
  exact H

private theorem pow_excess {q : ℝ} (hq : 0≤q) {n : ℕ} (hq' : (n:ℝ)*q≤1) :
    (1+q)^n-1≤2*((n:ℝ)*q) := by
  have h0 : 0≤(n:ℝ)*q := by positivity
  have h1 : 1+q ≤ Real.exp q := by simpa only [add_comm] using Real.add_one_le_exp q
  have h2 := pow_le_pow_left₀ (show 0≤1+q by positivity) h1 n
  rw [← Real.exp_nat_mul] at h2
  have hArg : |(n:ℝ)*q|≤1 := by simpa only [abs_of_nonneg h0] using hq'
  have hAbs := Real.abs_exp_sub_one_le hArg
  rw [abs_of_nonneg h0] at hAbs
  exact (sub_le_sub_right h2 _).trans ((le_abs_self _).trans hAbs)

/-- Both tested matrix-endpoint inverse coefficient budgets close
through all orders up to N. This finite-order formulation uses a
polynomial N enlargement of the source derivative base, avoiding
the need for complex extension or a global analytic inverse norm. -/
theorem inverse_endpoints_finite (ρ : ℝ) (x : V ι) (A B : Mat ι)
    (hA : Smooth A) (hB : Smooth B) (hAB : matProduct A B=Id) (hBA : matProduct B A=Id)
    (N : ℕ) {M G u : ℝ} (hM : 0≤M) (hG : 0≤G) (hu : 0<u)
    (h0 : Both (jetMatrix ρ x B 0) G)
    (hAjet : ∀ j,0<j → j≤N → Both (jetMatrix ρ x A j) (M*u^j)) :
    ∀ n≤N, Both (jetMatrix ρ x B n) (G*(2*u*((N:ℝ)+1)*(1+G*M))^n) := by
  let L := 2*u*((N:ℝ)+1)*(1+G*M)
  let q := u/L
  have hL : 0<L := by dsimp [L]; positivity
  have hq : 0≤q := div_nonneg hu.le hL.le
  have huq : L*q=u := by dsimp [q]; field_simp
  intro n hn
  change Both (jetMatrix ρ x B n) (G*L^n)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using h0
    | succ n =>
      have hN' : ((n+1:ℕ):ℝ)≤N := by exact_mod_cast hn
      have hGm : 0≤G*M := mul_nonneg hG hM
      have hnq : (((n+1:ℕ):ℝ))*q≤1 := by
        dsimp [q]
        rw [← mul_div_assoc,div_le_one hL]
        have h0' : (((n+1:ℕ):ℝ))*u≤((N:ℝ)+1)*u :=
          mul_le_mul_of_nonneg_right (by linarith only [hN']) hu.le
        have h1' := mul_nonneg hGm (mul_nonneg (show 0≤(N:ℝ)+1 by positivity) hu.le)
        dsimp [L]
        nlinarith only [h0',h1',mul_nonneg (show 0≤(N:ℝ)+1 by positivity) hu.le]
      have hsmall : G*M*((1+q)^(n+1)-1)≤1 := by
        refine (mul_le_mul_of_nonneg_left (pow_excess hq hnq) hGm).trans ?_
        dsimp [q]
        rw [show G*M*(2*(((n+1:ℕ):ℝ)*(u/L)))=(G*M*2*(((n+1:ℕ):ℝ))*u)/L by ring,
          div_le_one hL]
        have h0' := mul_le_mul_of_nonneg_left hN' (show 0≤G*M*2*u by positivity)
        dsimp [L]
        nlinarith only [h0',mul_nonneg hGm hu.le, mul_nonneg hu.le (show 0≤(N:ℝ)+1 by positivity)]
      let c := G*M*L^(n+1)*((1+q)^(n+1)-1)
      have hrest : Both (Rest ρ x A B (n+1)) c :=
        rest_bound ρ x A B _ hM hG hL hu hq huq
          (fun j hj hj'=>hAjet j hj (hj'.trans hn))
          (fun j hj=>ih j hj (hj.le.trans hn))
      have hc : 0≤c := by
        dsimp [c]
        have hpow : 1≤(1+q)^(n+1) := one_le_pow₀ (by linarith only [hq])
        positivity
      have hs := ((h0.product hG hc hrest).reindex (baseDerivEquiv (n+1))).smul (-1:ℝ)
      have H : Both (jetMatrix ρ x B (n+1)) (G*c) := by
        rw [inverse_recursion ρ x A B hA hB hAB hBA (n+1) (by omega)]
        simpa only [baseDerivEquiv,bankGraded,jetMatrix,jet,List.ofFn_zero,scaledDerivatives,
          Equiv.coe_fn_mk,abs_neg,abs_one,one_mul,neg_one_mul] using hs
      refine H.mono ?_
      have h1 := mul_le_mul_of_nonneg_right hsmall (show 0≤G*L^(n+1) by positivity)
      dsimp [c]
      nlinarith only [h1]


/-- A final composition of the inverse and the center derivative
costs only a single factor 2^n in its n-th coefficient budget. -/
theorem geometric_matProduct (ρ : ℝ) (x : V ι) (A B : Mat ι)
    (hA : Smooth A) (hB : Smooth B) (n : ℕ) {G M L : ℝ}
    (hG : 0≤G) (hM : 0≤M) (hL : 0≤L)
    (hAjet : ∀ j≤n,Both (jetMatrix ρ x A j) (G*L^j))
    (hBjet : ∀ j≤n,Both (jetMatrix ρ x B j) (M*L^j)) :
    Both (jetMatrix ρ x (matProduct A B) n) (G*M*(2*L)^n) := by
  have h (p : Allocation ι n) :
      Both (matTerm ρ x A B p) (G*M*L^n) := by
    have hP := p.length_eq
    have he : (G*L^p.left)*(M*L^p.right)=G*M*L^n := by
      rw [show L^n=L^p.left*L^p.right by rw [← pow_add,hP]]
      ring
    rw [← he]
    exact matTerm_bound ρ x A B p (by positivity) (by positivity)
      (hAjet _ (by omega)) (hBjet _ (by omega))
  have hlen (n : ℕ) : ((allocations (ι:=ι) n).length)=2^n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [allocations,List.length_append,List.length_map,ih,pow_succ]
      omega
  have hh := Both.listSum (allocations n) (matTerm ρ x A B) (fun _=>G*M*L^n) (fun p _=>h p)
  rw [jetMatrix_mul ρ x A B hA hB n]
  refine hh.mono ?_
  simp only [List.map_const',List.sum_replicate,nsmul_eq_mul,hlen,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
  linarith [show ((2:ℝ)^n)*(G*M*L^n)=G*M*(2^n*L^n) by ring]

end
end ColdStartV13.ClockMatrixInverse
#print axioms ColdStartV13.ClockMatrixInverse.inverse_recursion
#print axioms ColdStartV13.ClockMatrixInverse.inverse_endpoints_finite
#print axioms ColdStartV13.ClockMatrixInverse.geometric_matProduct
