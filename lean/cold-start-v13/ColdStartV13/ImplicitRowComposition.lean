import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import ColdStartV13.ImplicitRowMajorant
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import ColdStartV13.ImplicitRowTaylor

/-!
# Ordered positive compositions and the scalar row majorant.
-/

namespace ColdStartV13.ImplicitRowComposition

open Finset Polynomial
noncomputable section

private def positiveFiber (n k : ℕ) : Finset (Fin k →₀ ℕ) :=
  (finsuppAntidiag univ n).filter (fun v => ∀ i, 0 < v i)

private theorem mem_positiveFiber {n k : ℕ} (v : Fin k →₀ ℕ) :
    v ∈ positiveFiber n k ↔ (∑ i, v i) = n ∧ (∀ i, 0 < v i) := by
  simp [positiveFiber, mem_finsuppAntidiag]

private def toComp {n k : ℕ} (v : positiveFiber n k) :
    {c : Composition n // c.length = k} := by
  have hv := (mem_positiveFiber v.val).mp v.property
  refine ⟨⟨List.ofFn v.val, ?_, ?_⟩, List.length_ofFn⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact hv.2 j
  · rw [List.sum_ofFn]
    exact hv.1

private theorem toComp_blocks (n k : ℕ) (v : positiveFiber n k) (i : Fin k) :
    (toComp v).1.blocksFun (Fin.cast (toComp v).2.symm i) = v.val i := by
  simp [toComp, Composition.blocksFun]
  rfl

private theorem toComp_bijective (n k : ℕ) :
    Function.Bijective (toComp (n:=n) (k:=k)) := by
  constructor
  · intro v w h
    apply Subtype.ext
    ext i
    have e := congrArg (fun c : {c : Composition n // c.length = k} =>
      c.1.blocksFun (Fin.cast c.2.symm i)) h
    simpa only [toComp_blocks] using e
  · intro c
    let v : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm
      (fun i => c.1.blocksFun (Fin.cast c.2.symm i))
    have hv (i : Fin k) : v i = c.1.blocksFun (Fin.cast c.2.symm i) := by
      simp [v]
    have hm : v ∈ positiveFiber n k := by
      rw [mem_positiveFiber]
      constructor
      · simp_rw [hv]
        calc
          _ = ∑ i : Fin c.1.length, c.1.blocksFun i :=
            Fintype.sum_equiv (finCongr c.2.symm) _ _ (fun i => rfl)
          _ = _ := c.1.sum_blocksFun
      · intro i
        rw [hv]
        exact c.1.blocks_pos (c.1.blocksFun_mem_blocks _)
    refine ⟨⟨v,hm⟩,?_⟩
    apply Subtype.ext
    apply Composition.ext
    change List.ofFn v = c.1.blocks
    rw [← c.1.ofFn_blocksFun]
    rw [show (⇑v) = (fun i => c.1.blocksFun (Fin.cast c.2.symm i)) from funext hv]
    exact (List.ofFn_congr c.2 c.1.blocksFun).symm

/-- At one fixed length, every positive tuple contributing to a scalar
power corresponds to exactly one ordered composition (and vice versa).
Zero entries in the coefficient product give zero by the constant term
hypothesis. -/
theorem coeff_pow_eq_positive_compositions (p : ℝ[X]) (h0 : p.coeff 0 = 0) (n k : ℕ) :
    (p^k).coeff n = ∑ c : {c : Composition n // c.length = k},
      ∏ i : Fin c.val.length, p.coeff (c.val.blocksFun i) := by
  classical
  have hp := PowerSeries.coeff_prod (f := fun _ : Fin k => (p : PowerSeries ℝ)) n univ
  simp only [prod_const, card_univ, Fintype.card_fin, ← Polynomial.coe_pow, Polynomial.coeff_coe] at hp
  rw [hp]
  have hf : (∑ v ∈ positiveFiber n k, ∏ i, p.coeff (v i)) =
      ∑ v ∈ finsuppAntidiag (univ : Finset (Fin k)) n, ∏ i, p.coeff (v i) := by
    apply sum_subset (filter_subset _ _)
    intro v hv hnot
    have hz : ∃ i, v i = 0 := by
      by_contra! hz
      apply hnot
      exact mem_filter.mpr ⟨hv,fun i => Nat.pos_of_ne_zero (hz i)⟩
    obtain ⟨i,hi⟩ := hz
    exact prod_eq_zero (mem_univ i) (hi ▸ h0)
  rw [← hf, ← sum_attach]
  let e := Equiv.ofBijective toComp (toComp_bijective n k)
  change (∑ v : positiveFiber n k, ∏ i, p.coeff (v.val i)) = _
  refine Fintype.sum_equiv e _ _ fun v => ?_
  change _ = ∏ i : Fin (toComp v).1.length, p.coeff ((toComp v).1.blocksFun i)
  rw [← (finCongr (toComp v).2.symm).prod_comp (fun i => p.coeff ((toComp v).1.blocksFun i))]
  exact prod_congr rfl (fun i _ => congrArg p.coeff (toComp_blocks n k v i).symm)


/-- Full scalar geometric coefficient equals the unweighted sum over
all actual ordered compositions of positive degree, exactly matching
the index set of the multivariate Fréchet chain rule. -/
theorem coeff_geometric_eq_compositions (p : ℝ[X]) (h0 : p.coeff 0 = 0) {n : ℕ}
    (hn : 0<n) :
    (∑ j ∈ range n, p^(j+1)).coeff n =
      ∑ c : Composition n, ∏ i : Fin c.length, p.coeff (c.blocksFun i) := by
  classical
  let F := fun c : Composition n => ∏ i : Fin c.length, p.coeff (c.blocksFun i)
  have hl (c : Composition n) : 0 < c.length := c.length_pos_of_pos hn
  have hmap : ∀ c ∈ (univ : Finset (Composition n)), c.length-1 ∈ range n :=
    fun c _ => mem_range.mpr (by have hc := c.length_le; have hh := hl c; omega)
  rw [← sum_fiberwise_of_maps_to hmap F]
  simp only [finsetSum_coeff]
  apply sum_congr rfl
  intro j _
  rw [coeff_pow_eq_positive_compositions p h0]
  let s := (univ : Finset (Composition n)).filter (fun c => c.length-1=j)
  let e : {c : Composition n // c.length = j+1} ≃ s := {
    toFun := fun c => ⟨c.val, mem_filter.mpr ⟨mem_univ _, by rw [c.prop,Nat.add_sub_cancel]⟩⟩
    invFun := fun c => ⟨c.val,by have h := (mem_filter.mp c.prop).2; have hz := hl c.val; omega⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  change (∑ c : {c : Composition n // c.length = j+1}, F c.val) = ∑ c ∈ s, F c
  calc
    _ = ∑ c : s, F c.val :=
      Fintype.sum_equiv e (fun c => F c.val) (fun c => F c.val) (fun _ => rfl)
    _ = _ := Finset.sum_finset_coe F s


open ColdStartV13.ImplicitRowTaylor
open scoped ContDiff

variable {E V I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [Fintype I]

/-- The canonical coefficient of the genuine coupled displacement
has the exact ordinary multilinear operator majorization by products
over ordered compositions. This is the ordinary multilinear operator
norm only; the manuscript split/tested norm requires the separate
tensor-network factor estimates. -/
theorem coupled_jet_norm_le (A : I → I → ℝ) (f : I → V → V) (Y d : E → I → V)
    (hY : ContDiff ℝ ω Y) (hf : ∀ j, ContDiff ℝ ω (f j))
    (h : ∀ x i, Y x i-d x i = ∑ j, A i j • f j (Y x j))
    (i : I) (x : E) (n : ℕ) :
    ‖jet (fun z => Y z i-d z i) x n‖ ≤
      ∑ j, |A i j| * ∑ c : Composition n,
        ‖jet (f j) (Y x j) c.length‖ * ∏ k, ‖jet (fun z => Y z j) x (c.blocksFun k)‖ := by
  let S j := (jet (f j) (Y x j)).comp (jet (fun z => Y z j) x) n
  let W j := (n.factorial:ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), (S j).domDomCongr σ
  have he : jet (fun z => Y z i-d z i) x n = ∑ j, A i j • W j := by
    ext v
    simp only [W, S, _root_.sum_apply, smul_apply, ContinuousMultilinearMap.domDomCongr_apply]
    simpa only [FormalMultilinearSeries.comp, _root_.sum_apply,Function.comp_def] using
      coupled_jet_apply A f Y d hY hf h i x n v
  have hw (j : I) : ‖W j‖ ≤ ‖S j‖ := by
    have hn : 0 < (n.factorial:ℝ) := by positivity
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le)]
    calc
      _ ≤ (n.factorial:ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ‖(S j).domDomCongr σ‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)
      _ = _ := by
        simp only [ContinuousMultilinearMap.norm_domDomCongr,sum_const,card_univ,Fintype.card_perm,
          Fintype.card_fin,nsmul_eq_mul]
        rw [← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]
  rw [he]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro j _
  rw [norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (hw j).trans ?_
  exact (norm_sum_le _ _).trans (sum_le_sum fun c _ =>
    FormalMultilinearSeries.compAlongComposition_norm _ _ _)

/-- Ordinary analytic operator coefficient estimate normalized at
the actual scales `h` and `b`. The norm data are per input jet and
outer force jet, not assumed of the actual coupled displacement. -/
theorem normalized_coupled_jet_le_geom (A : I → I → ℝ) (f : I → V → V)
    (Y d : E → I → V) (hY : ContDiff ℝ ω Y) (hf : ∀ j, ContDiff ℝ ω (f j))
    (h : ∀ x i, Y x i-d x i = ∑ j, A i j • f j (Y x j))
    (x : E) (i : I) {n : ℕ} (hn : 0<n) {a L b s : ℝ}
    (ha : 0≤a) (hb : 0<b) (hs : 0<s) (hrow : ∑ j, |A i j| ≤ L)
    (P : ℝ[X]) (hP0 : P.coeff 0 = 0) (hP : ∀ k, 0 ≤ P.coeff k)
    (hOuter : ∀ j k, 0<k → ‖jet (f j) (Y x j) k‖ ≤
      a*(2:ℝ)^k*s/s^k)
    (hInner : ∀ j k, 0<k → k≤n → ‖jet (fun z => Y z j) x k‖ ≤
      s*b^k/s^k*P.coeff k) :
    ‖jet (fun z => Y z i-d z i) x n‖ ≤
      (a*L*s*b^n/s^n)*((∑ k ∈ range n, (C 2*P)^(k+1)).coeff n) := by
  let Q := C 2 * P
  let t := a*s*b^n/s^n
  let Csum := ∑ c : Composition n, ∏ k, Q.coeff (c.blocksFun k)
  have hc (c : Composition n) : 0 < c.length := c.length_pos_of_pos hn
  have hQ (k : ℕ) : 0 ≤ Q.coeff k := by
    simp only [Q, coeff_C_mul]
    exact mul_nonneg (by norm_num) (hP k)
  have hsC : 0 ≤ Csum := sum_nonneg fun c _ => prod_nonneg fun k _ => hQ (c.blocksFun k)
  have hQ0 : Q.coeff 0 = 0 := by simp [Q,hP0]
  have hterm (j : I) (c : Composition n) :
      ‖jet (f j) (Y x j) c.length‖ * ∏ k, ‖jet (fun z => Y z j) x (c.blocksFun k)‖ ≤
        t * ∏ k, Q.coeff (c.blocksFun k) := by
    have h0 (k : Fin c.length) : 0 < c.blocksFun k := c.blocks_pos (c.blocksFun_mem_blocks k)
    let k := c.length
    have hprod :
        (∏ u : Fin c.length, s*b^(c.blocksFun u)/s^(c.blocksFun u)*P.coeff (c.blocksFun u)) =
          (s^k*b^n/s^n) * ∏ u : Fin c.length, P.coeff (c.blocksFun u) := by
      rw [prod_mul_distrib,prod_div_distrib,prod_mul_distrib,prod_const,
        card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,c.sum_blocksFun]
    calc
      _ ≤ (a*(2:ℝ)^k*s/s^k) *
          ∏ u : Fin c.length, s*b^(c.blocksFun u)/s^(c.blocksFun u)*P.coeff (c.blocksFun u) := by
        refine mul_le_mul (hOuter j k (hc c)) ?_ (by positivity) (by positivity)
        exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun u _ => hInner j _ (h0 u) (c.blocksFun_le u))
      _ = _ := by
        rw [hprod]
        simp only [Q, coeff_C_mul,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
        change (a*2^k*s/s^k) * (s^k*b^n/s^n * _) = (a*s*b^n/s^n)*(2^k*_)
        field_simp [hs.ne']
  have hr := coupled_jet_norm_le A f Y d hY hf h i x n
  calc
    _ ≤ ∑ j, |A i j| * ∑ c : Composition n, t * ∏ k, Q.coeff (c.blocksFun k) :=
      hr.trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => hterm j c) (abs_nonneg _))
    _ = (∑ j, |A i j|) * (t*Csum) := by simp only [← mul_sum,Csum,sum_mul]
    _ ≤ L * (t*Csum) := mul_le_mul_of_nonneg_right hrow (mul_nonneg (by dsimp [t]; positivity) hsC)
    _ = _ := by
      rw [coeff_geometric_eq_compositions Q hQ0 hn]
      dsimp [t,Csum,Q]
      ring

open ColdStartV13.ImplicitRowMajorant

/-- All ordinary multilinear operator coefficients of the finite
coupled row displacement satisfy the manuscript-scale bound, from the
outer coefficients and affine input bounds. The Hilbert split/tested
norm remains separate. -/
theorem ordinary_coupled_row_jet_bound [Nonempty I]
    (A : I → I → ℝ) (f : I → V → V) (Y d : E → I → V)
    (hY : ContDiff ℝ ω Y) (hd : ContDiff ℝ ω d) (hf : ∀ j, ContDiff ℝ ω (f j))
    (h : ∀ x i, Y x i-d x i = ∑ j, A i j • f j (Y x j))
    (x : E) {a L b s : ℝ} (ha : 0≤a) (hL : 0≤L) (hb : 0<b) (hs : 0<s)
    (hasmall : a*L≤1/8) (hrow : ∀ i, ∑ j, |A i j| ≤ L)
    (hOuter : ∀ j k, 0<k → ‖jet (f j) (Y x j) k‖ ≤ a*(2:ℝ)^k*s/s^k)
    (hAffine : ∀ j k, 0<k → ‖jet (fun z => d z j) x k‖ ≤ (if k=1 then b else 0))
    (i : I) {n : ℕ} (hn : 0<n) :
    ‖jet (fun z => Y z i-d z i) x n‖ ≤ a*L*s*(8*b)^n/s^n := by
  classical
  let N (j : I) (k : ℕ) := ‖jet (fun z => Y z j-d z j) x k‖
  let R (k : ℕ) : ℝ := s*b^k/s^k
  let D (k : ℕ) := (univ : Finset I).sup' univ_nonempty (fun j => N j k)
  let c k := D k / R k
  have hNj (j : I) (k : ℕ) : N j k ≤ D k :=
    Finset.le_sup' (s := (univ : Finset I)) (fun j => N j k) (mem_univ j)
  have hR (k : ℕ) : 0<R k := by dsimp [R]; positivity
  have hD (k : ℕ) : 0 ≤ D k := (norm_nonneg _).trans (hNj i k)
  have hc (k : ℕ) : 0 ≤ c k := div_nonneg (hD k) (hR k).le
  have hCR (k : ℕ) : R k*c k = D k := by
    dsimp [c]
    field_simp [(hR k).ne']
  have hJ (j : I) (k : ℕ) : ‖jet (fun z => Y z j) x k‖ ≤
      ‖jet (fun z => d z j) x k‖ + N j k := by
    have hej : (fun z => Y z j) = fun z => d z j + (Y z j-d z j) := by
      funext z
      abel
    have h1 : ContDiff ℝ ω (fun z => d z j) := contDiff_pi.mp hd j
    have h2 : ContDiff ℝ ω (fun z => Y z j-d z j) := (contDiff_pi.mp hY j).sub h1
    have heJ : jet (fun z => Y z j) x k =
        jet (fun z => d z j) x k + jet (fun z => Y z j-d z j) x k := by
      rw [hej]
      simp only [jet, fun_iteratedFDeriv_add_apply (h1.of_le (by simp)).contDiffAt
        (h2.of_le (by simp)).contDiffAt, smul_add]
    rw [heJ]
    exact norm_add_le _ _
  have hsRec : SourceRecursion c (a*L) := by
    intro k hk
    let P := X + trunc c k
    have hP0 : P.coeff 0 = 0 := by simp [P,trunc,finsetSum_coeff,coeff_monomial]
    have hP (j : ℕ) : 0≤P.coeff j := by
      simp only [P,coeff_add,coeff_X,trunc,finsetSum_coeff,coeff_monomial]
      refine add_nonneg (by split <;> norm_num) ?_
      exact sum_nonneg (fun i _ => by split; exact hc _; exact le_rfl)
    have ht (l : ℕ) (hl : 0<l) (hl' : l≤k) :
        (trunc c k).coeff l = c l := by
      obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
      simp only [trunc,finsetSum_coeff,coeff_monomial]
      rw [sum_eq_single v]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hn
        exact (hn (mem_range.mpr (by omega))).elim
    have hI (j : I) (l : ℕ) (hl : 0<l) (hl' : l≤k) :
        ‖jet (fun z => Y z j) x l‖ ≤ s*b^l/s^l * P.coeff l := by
      have haff : (if l=1 then b else 0) = R l*(if l=1 then 1 else 0) := by
        split
        · subst l
          dsimp [R]
          field_simp [hs.ne']
        · ring
      calc
        _ ≤ (if l=1 then b else 0)+D l := (hJ j l).trans (add_le_add (hAffine j l hl) (hNj j l))
        _ = _ := by
          rw [haff, ← hCR l]
          simp only [P,coeff_add,coeff_X,ht l hl hl']
          change _ = R l * _
          by_cases h1 : l=1
          · simp [h1,mul_add]
          · simp [h1,Ne.symm h1]
    have hm (j : I) : N j k ≤
        (a*L*R k)*((∑ l ∈ range k, (C 2*P)^(l+1)).coeff k) := by
      simpa only [N,R,mul_assoc,mul_div_assoc] using
        normalized_coupled_jet_le_geom A f Y d hY hf h x j hk ha hb hs (hrow j) P hP0 hP hOuter hI
    have hmax : D k ≤ (a*L*R k)*((∑ l ∈ range k, (C 2*P)^(l+1)).coeff k) :=
      sup'_le _ _ (fun j _ => hm j)
    change D k/R k ≤ (C (a*L) * ∑ l ∈ range k, (C 2*P)^(l+1)).coeff k
    rw [coeff_C_mul]
    apply (div_le_iff₀ (hR k)).mpr
    exact hmax.trans_eq (by ring)
  have hcn := coefficient_le_of_source hc (mul_nonneg ha hL) hasmall hsRec hn
  refine (hNj i n).trans ?_
  rw [← hCR n]
  refine (mul_le_mul_of_nonneg_left hcn (hR n).le).trans_eq ?_
  dsimp [R]
  rw [mul_pow]
  ring

end
end ColdStartV13.ImplicitRowComposition
