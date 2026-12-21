import ColdStartV13.ImplicitRowStars
import ColdStartV13.ImplicitRowTensorSums
import ColdStartV13.ImplicitRowTensorPadding

namespace ColdStartV13.ClockAllSlotMatrixProduct

open Finset ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStars

noncomputable section

universe u
variable {I D E : Type u} [Fintype I] [Fintype D] [Fintype E]

abbrev Slots (D : Type u) := (D ⊕ PUnit.{1}) ⊕ PUnit.{1}

def matrixTensor (M : (D→I)→I→I→ℝ) : Tensor (Slots D) I :=
  fun z=> M (fun d=>z (.inl (.inl d))) (z (.inl (.inr PUnit.unit))) (z (.inr PUnit.unit))

def transpose (M : (D→I)→I→I→ℝ) : (D→I)→I→I→ℝ :=
  fun w i j=>M w j i

def product (M : (D→I)→I→I→ℝ) (N : (E→I)→I→I→ℝ) :
    ((D⊕E)→I)→I→I→ℝ :=
  fun z i k=>∑ j,M (z ∘ Sum.inl) i j * N (z ∘ Sum.inr) j k

private def swapEnds (D : Type u) : Slots D ≃ Slots D where
  toFun
    | .inl (.inl d) => .inl (.inl d)
    | .inl (.inr p) => .inr p
    | .inr p => .inl (.inr p)
  invFun
    | .inl (.inl d) => .inl (.inl d)
    | .inl (.inr p) => .inr p
    | .inr p => .inl (.inr p)
  left_inv x := by rcases x with (⟨d|p⟩|p) <;> rfl
  right_inv x := by rcases x with (⟨d|p⟩|p) <;> rfl

private def joinOrder (D E : Type u) : (D⊕PUnit.{1})⊕(E⊕PUnit.{1}) ≃ Slots (D⊕E) where
  toFun
    | .inl (.inl d) => .inl (.inl (.inl d))
    | .inl (.inr p) => .inl (.inr p)
    | .inr (.inl e) => .inl (.inl (.inr e))
    | .inr (.inr p) => .inr p
  invFun
    | .inl (.inl (.inl d)) => .inl (.inl d)
    | .inl (.inl (.inr e)) => .inr (.inl e)
    | .inl (.inr p) => .inl (.inr p)
    | .inr p => .inr (.inr p)
  left_inv x := by rcases x with (⟨d|p⟩|⟨e|p⟩) <;> rfl
  right_inv x := by rcases x with (⟨⟨d|e⟩|p⟩|p) <;> rfl

omit [Fintype I] [Fintype D] in
private theorem transpose_tensor (M : (D→I)→I→I→ℝ) :
    matrixTensor (transpose M) = rename (swapEnds D) (matrixTensor M) := rfl

omit [Fintype D] [Fintype E] in
private theorem product_tensor (M : (D→I)→I→I→ℝ) (N : (E→I)→I→I→ℝ) :
    matrixTensor (product M N) =
      rename (joinOrder D E) (tensorJoin (matrixTensor M) (matrixTensor (transpose N))) := rfl

/-- A contracted matrix-derivative product keeps the same anisotropic
reference in every exterior slot, including the derivative directions.
The right-hand tensor is oriented with its output as the joined edge. -/
theorem product_allSlots (M : (D→I)→I→I→ℝ) (N : (E→I)→I→I→ℝ)
    (H : (I→ℝ)→ℝ) (hH : ∀ w,0≤H w) {p q pT qT : ℝ}
    (hp : 0≤p) (hq : 0≤q)
    (hM : allSplits (matrixTensor M) p) (hN : allSplits (matrixTensor N) q)
    (hMT : allTests (matrixTensor M) (fun _ w=>H w) pT)
    (hNT : allTests (matrixTensor N) (fun _ w=>H w) qT) :
    allSplits (matrixTensor (product M N)) (p*q) ∧
    allTests (matrixTensor (product M N)) (fun _ w=>H w) (max (pT*q) (p*qT)) := by
  have hN' : allSplits (matrixTensor (transpose N)) q := by
    rw [transpose_tensor]
    exact allSplits_rename _ hN
  have hNT' : allTests (matrixTensor (transpose N)) (fun _ w=>H w) qT := by
    rw [transpose_tensor]
    exact allTests_rename _ hNT
  have hP := allSplits_tensorJoin hp hq hM hN'
  have hT := allTests_tensorJoin hp hq hM hN' hMT hNT'
  rw [product_tensor]
  refine ⟨allSplits_rename _ hP,?_⟩
  have hT' : allTests (tensorJoin (matrixTensor M) (matrixTensor (transpose N)))
      (fun _ w=>H w) (max (pT*q) (p*qT)) := by
    intro i w
    have hi := hT i w
    cases i with
    | inl i =>
      simp only [Sum.elim_inl,one_mul] at hi
      exact hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hH w))
    | inr i =>
      simp only [Sum.elim_inr,one_mul] at hi
      exact hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hH w))
  exact allTests_rename _ hT'

section Prices

variable {G : Type u} [Fintype G]

def reindex (e : D ≃ E) (M : (D→I)→I→I→ℝ) : (E→I)→I→I→ℝ :=
  fun w => M (w ∘ e)

omit [Fintype I] [Fintype D] [Fintype E] in
theorem matrixTensor_reindex (e : D ≃ E) (M : (D→I)→I→I→ℝ) :
    matrixTensor (reindex e M) =
      rename (Equiv.sumCongr (Equiv.sumCongr e (Equiv.refl _)) (Equiv.refl _))
        (matrixTensor M) := rfl

def Bound (M : (D→I)→I→I→ℝ) (H : (I→ℝ)→ℝ) (p t : ℝ) : Prop :=
  allSplits (matrixTensor M) p ∧ allTests (matrixTensor M) (fun _ w=>H w) t

theorem Bound.relabel (e : D ≃ E) {M : (D→I)→I→I→ℝ} {H : (I→ℝ)→ℝ} {p t : ℝ}
    (h : Bound M H p t) : Bound (reindex e M) H p t := by
  unfold Bound
  rw [matrixTensor_reindex]
  exact ⟨allSplits_rename _ h.1,allTests_rename _ h.2⟩

theorem Bound.contract (e : D⊕E ≃ G) {M : (D→I)→I→I→ℝ} {N : (E→I)→I→I→ℝ}
    {H : (I→ℝ)→ℝ} (hH : ∀ w,0≤H w) {p q pT qT : ℝ} (hp : 0≤p) (hq : 0≤q)
    (hM : Bound M H p pT) (hN : Bound N H q qT) :
    Bound (reindex e (product M N)) H (p*q) (max (pT*q) (p*qT)) := by
  exact Bound.relabel e (product_allSlots M N H hH hp hq hM.1 hN.1 hM.2 hN.2)

open ColdStartV13.ImplicitRowTensorSums

theorem Bound.smul {M : (D→I)→I→I→ℝ} {H : (I→ℝ)→ℝ} {p t : ℝ}
    (h : Bound M H p t) (c : ℝ) :
    Bound (fun w i j=>c*M w i j) H (|c| * p) (|c| * t) := by
  have he : matrixTensor (fun w i j=>c*M w i j) =
      linearCombination (fun _ : PUnit.{1}=>c) (fun _=>matrixTensor M) := by
    funext z
    simp [linearCombination,matrixTensor]
  unfold Bound
  rw [he]
  refine ⟨?_,?_⟩
  · simpa using allSplits_linearCombination (fun _ : PUnit.{1}=>c) (fun _=>p)
      (fun _=>matrixTensor M) (fun _=>h.1)
  · intro i v
    simpa only [Fintype.sum_unique, PUnit.default_eq_unit, one_mul, mul_assoc] using
      allTests_linearCombination (fun _ : PUnit.{1}=>c) (fun _=>matrixTensor M)
        (fun _ _ w=>H w) (fun _=>t) (fun _=>h.2) i v

theorem Bound.add {M N : (D→I)→I→I→ℝ} {H : (I→ℝ)→ℝ}
    {p q pT qT : ℝ} (hM : Bound M H p pT) (hN : Bound N H q qT) :
    Bound (fun w i j=>M w i j+N w i j) H (p+q) (pT+qT) := by
  let T := fun b : Bool => if b then matrixTensor N else matrixTensor M
  let c := fun b : Bool => if b then q else p
  let cT := fun b : Bool => if b then qT else pT
  have he : matrixTensor (fun w i j=>M w i j+N w i j) =
       linearCombination (fun _ : Bool=>1) T := by
    funext z
    simp [linearCombination,T,matrixTensor]
    ac_rfl
  have hS (b : Bool) : allSplits (T b) (c b) := by cases b <;> simpa [T,c] using (by first | exact hM.1 | exact hN.1)
  have hT (b : Bool) : allTests (T b) (fun _ w=>H w) (cT b) := by
    cases b
    · exact hM.2
    · exact hN.2
  unfold Bound
  rw [he]
  refine ⟨?_,?_⟩
  · simpa [Fintype.sum_bool,c,add_comm] using allSplits_linearCombination (fun _ : Bool=>1) c T hS
  · intro i w
    simpa [Fintype.sum_bool,cT,add_comm,add_mul] using
      allTests_linearCombination (fun _ : Bool=>1) T (fun _ _ w=>H w) cT hT i w

/-- The exact identity-zero-jet bank has no derivative labels. -/
def identity [DecidableEq I] : (PEmpty.{u+1}→I)→I→I→ℝ :=
  fun _ i j=>if i=j then 1 else 0

variable [DecidableEq I]

omit [Fintype D] in
theorem identity_product (M : (D→I)→I→I→ℝ) :
    reindex (Equiv.emptySum PEmpty D) (product identity M)=M := by
  funext w i k
  unfold reindex product identity
  simp
  rfl

omit [Fintype D] in
theorem product_identity (M : (D→I)→I→I→ℝ) :
    reindex (Equiv.sumEmpty D PEmpty) (product M identity)=M := by
  funext w i k
  unfold reindex product identity
  simp
  rfl

/-- At a left inverse factor peel off its identity and contract only
the weighted inverse deviation; no Hessian majorant on identity is used. -/
theorem Bound.leftInverse {J E₀ : (PEmpty.{u+1}→I)→I→I→ℝ} {M : (D→I)→I→I→ℝ}
    {H : (I→ℝ)→ℝ} {a aT e eT : ℝ} (hH : ∀ w,0≤H w) (ha : 0≤a) (he : 0≤e)
    (hJ : ∀ w i j,J w i j=identity w i j+E₀ w i j)
    (hE : Bound E₀ H e eT) (hM : Bound M H a aT) :
    Bound (reindex (Equiv.emptySum PEmpty D) (product J M)) H
      (a+e*a) (aT+max (eT*a) (e*aT)) := by
  have hB := Bound.contract (Equiv.emptySum PEmpty D) hH he ha hE hM
  have heq : reindex (Equiv.emptySum PEmpty D) (product J M) =
      fun w i j=> M w i j + reindex (Equiv.emptySum PEmpty D) (product E₀ M) w i j := by
    funext w i j
    conv_rhs => lhs; rw [← identity_product M]
    unfold reindex product
    simp only [hJ, add_mul, sum_add_distrib]
  rw [heq]
  exact hM.add hB

/-- Right identity peeling gives the other truly unchanged endpoint. -/
theorem Bound.rightInverse {J E₀ : (PEmpty.{u+1}→I)→I→I→ℝ} {M : (D→I)→I→I→ℝ}
    {H : (I→ℝ)→ℝ} {a aT e eT : ℝ} (hH : ∀ w,0≤H w) (ha : 0≤a) (he : 0≤e)
    (hJ : ∀ w i j,J w i j=identity w i j+E₀ w i j)
    (hE : Bound E₀ H e eT) (hM : Bound M H a aT) :
    Bound (reindex (Equiv.sumEmpty D PEmpty) (product M J)) H
      (a+a*e) (aT+max (aT*e) (a*eT)) := by
  have hB := Bound.contract (Equiv.sumEmpty D PEmpty) hH ha he hM hE
  have heq : reindex (Equiv.sumEmpty D PEmpty) (product M J) =
      fun w i j=> M w i j + reindex (Equiv.sumEmpty D PEmpty) (product M E₀) w i j := by
    funext w i j
    conv_rhs => lhs; rw [← product_identity M]
    unfold reindex product
    simp only [hJ, mul_add, sum_add_distrib]
  rw [heq]
  exact hM.add hB

end Prices

section SkewLift

open ColdStartV13.ImplicitRowTensorPadding
open ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSums
open private ColdStartV13.ImplicitRowTensorSlots.splitFor ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq from ColdStartV13.ImplicitRowTensorSlots
open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots

private theorem pad_uniform {S U : Type*} [Fintype S] [Fintype U]
    (e : S→I↪U) (T : Tensor S I) (G : (I→ℝ)→ℝ) {p t : ℝ} (hp : 0≤p)
    (hS : allSplits T p) (hT : allTests T (fun _ w=>G w) t) :
    allSplits (padTensor (D:=fun _=>I) e T) p ∧
      allTests (padTensor (D:=fun _=>I) e T) (fun s w=>G (w∘e s)) t := by
  classical
  constructor
  · apply (allSplits_padTensor_iff e T hp).mpr
    intro p' hpos hneg
    have hh := hS p' hpos hneg
    unfold ColdStartV13.ImplicitRowTensorSlots.splitFor at hh
    have eq : multiFlatten (D:=fun _ : S=>I) T p' = flatten T p' := by
      funext l r
      unfold multiFlatten flatten
      rfl
    rw [eq]
    exact (ColdStartV13.ImplicitRowTensorSlots.splitBound_instanceEq
      (Fintype.ofFinite _) inferInstance (Fintype.ofFinite _) inferInstance _ _).mp hh
  · apply (allTests_padTensor_iff (D:=fun _=>I) e T (fun _=>G) t).mpr
    intro i w
    have hh := hT i w
    unfold hsNorm at hh
    rw [ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm] at hh
    have he : multiTest (D:=fun _ : S=>I) T i w = testAt T i w := by
      funext u
      unfold multiTest testAt
      apply sum_congr rfl
      intro k _
      congr 1
      apply congrArg T
      funext s
      by_cases h : s=i
      · subst s
        simp [multiInsert]
      · simp [multiInsert,h]
    rwa [he]

private def Wleft : I ↪ I⊕I := ⟨Sum.inl,Sum.inl_injective⟩
private def Gright : I ↪ I⊕I := ⟨Sum.inr,Sum.inr_injective⟩

/-- Derivative letters are W; matrix output is W and input is G. -/
def positiveSlots : Slots D→I↪I⊕I
  | .inl _ => Wleft
  | .inr _ => Gright

/-- Transposed exterior letters swap W/G; derivatives still are W. -/
def negativeSlots : Slots D→I↪I⊕I
  | .inl (.inl _) => Wleft
  | .inl (.inr _) => Gright
  | .inr _ => Wleft

/-- The two active off-diagonal coefficient blocks of the real
W/G skew matrix, with every non-W derivative direction zero-padded. -/
def physicalSkewTensor (M : (D→I)→I→I→ℝ) : Tensor (Slots D) (I⊕I) :=
  fun z=> padTensor positiveSlots (matrixTensor M) z -
    padTensor negativeSlots (matrixTensor (transpose M)) z

theorem physicalSkew_allSlots (M : (D→I)→I→I→ℝ)
    (H : (I→ℝ)→ℝ) {p t : ℝ} (hp : 0≤p) (ht : 0≤t)
    (hM : Bound M H p t) :
    let Q := fun w : I⊕I→ℝ => Real.sqrt ((H (w∘Sum.inl))^2+(H (w∘Sum.inr))^2)
    allSplits (physicalSkewTensor M) (p+p) ∧
    allTests (physicalSkewTensor M) (fun _ w=>Q w) (t+t) := by
  intro Q
  let T := matrixTensor M
  let T' := matrixTensor (transpose M)
  have hS' : allSplits T' p := by
    unfold T'
    rw [transpose_tensor]
    exact allSplits_rename _ hM.1
  have hT' : allTests T' (fun _ w=>H w) t := by
    unfold T'
    rw [transpose_tensor]
    exact allTests_rename _ hM.2
  have h₁ := pad_uniform positiveSlots T H hp hM.1 hM.2
  have h₂ := pad_uniform negativeSlots T' H hp hS' hT'
  have hML (w : I⊕I→ℝ) : H (w∘Sum.inl) ≤ Q w := by
    calc
      _ ≤ |H (w∘Sum.inl)| := le_abs_self _
      _ = Real.sqrt ((H (w∘Sum.inl))^2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Q w := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hMR (w : I⊕I→ℝ) : H (w∘Sum.inr) ≤ Q w := by
    calc
      _ ≤ |H (w∘Sum.inr)| := le_abs_self _
      _ = Real.sqrt ((H (w∘Sum.inr))^2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Q w := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hw₁ : allTests (padTensor positiveSlots T) (fun _ w=>Q w) t := by
    intro s w
    apply (h₁.2 s w).trans
    apply mul_le_mul_of_nonneg_left _ ht
    rcases s with (a|a)
    · exact hML w
    · exact hMR w
  have hw₂ : allTests (padTensor negativeSlots T') (fun _ w=>Q w) t := by
    intro s w
    apply (h₂.2 s w).trans
    apply mul_le_mul_of_nonneg_left _ ht
    rcases s with (⟨d|a⟩|a)
    · exact hML w
    · exact hMR w
    · exact hML w
  let U := fun b : Bool => if b then padTensor negativeSlots T' else padTensor positiveSlots T
  let v := fun b : Bool => if b then (-1:ℝ) else 1
  have eQ : physicalSkewTensor M=linearCombination v U := by
    funext z
    simp [physicalSkewTensor,linearCombination,U,v,T,T',sub_eq_add_neg,add_comm]
  rw [eQ]
  have hS (b : Bool) : allSplits (U b) p := by cases b <;> first | exact h₁.1 | exact h₂.1
  have hT (b : Bool) : allTests (U b) (fun _ w=>Q w) t := by cases b <;> first | exact hw₁ | exact hw₂
  refine ⟨?_,?_⟩
  · simpa [v,Fintype.sum_bool] using allSplits_linearCombination v (fun _=>p) U hS
  · intro i w
    simpa [v,Fintype.sum_bool,add_mul] using
      allTests_linearCombination v U (fun _ _ w=>Q w) (fun _=>t) hT i w

end SkewLift

section SourceEndpoint

variable {I : Type} [Fintype I]

/-- Literal endpoint uncurrying at n derivative letters, before any norm
estimate, and with the differentiated matrix input as the final letter. -/
def endpointTensor {n : ℕ} (T : Tensor (PUnit.{1}⊕Fin (n+1)) I) :
    (Fin n→I)→I→I→ℝ :=
  fun word i j=>T (Sum.elim (fun _=>i) (Fin.snoc word j))

private def nativeEndpointSlots (n : ℕ) : Slots (Fin n) ≃ (PUnit.{1}⊕Fin (n+1)) where
  toFun
    | .inl (.inl j) => .inr j.castSucc
    | .inl (.inr p) => .inl p
    | .inr _ => .inr (Fin.last n)
  invFun
    | .inl p => .inl (.inr p)
    | .inr j => Fin.lastCases (.inr PUnit.unit) (fun k=>.inl (.inl k)) j
  left_inv x := by
    rcases x with (⟨j|p⟩|p)
    · simp
    · rfl
    · cases p; simp
  right_inv x := by
    rcases x with (p|j)
    · rfl
    · induction j using Fin.lastCases <;> simp

omit [Fintype I] in
theorem endpointTensor_eq_rename {n : ℕ} (T : Tensor (PUnit.{1}⊕Fin (n+1)) I) :
    matrixTensor (endpointTensor T) = rename (nativeEndpointSlots n).symm T := by
  funext z
  unfold matrixTensor endpointTensor rename
  apply congrArg T
  funext j
  cases j with
  | inl p => cases p; rfl
  | inr j =>
    induction j using Fin.lastCases with
    | last => simp [nativeEndpointSlots]
    | cast j => simp [nativeEndpointSlots]

/-- The original terminal mixed slot estimates yield all derivative-bank
tests and all splits of the exact native Hessian/third derivative reading. -/
theorem bound_endpointTensor {n : ℕ} (T : Tensor (PUnit.{1}⊕Fin (n+1)) I)
    (H : (I→ℝ)→ℝ) {p t : ℝ} (hS : allSplits T p) (hT : allTests T (fun _ w=>H w) t) :
    Bound (endpointTensor T) H p t := by
  unfold Bound
  rw [endpointTensor_eq_rename]
  exact ⟨allSplits_rename _ hS,allTests_rename _ hT⟩

end SourceEndpoint

section Unscale

/-- Undo a fixed clock derivative normalization to recover the physical
jet price. The common Hessian test itself is not rescaled. -/
theorem Bound.unscale {D : Type u} [Fintype D] {M : (D→I)→I→I→ℝ}
    {H : (I→ℝ)→ℝ} {s p t : ℝ} (hs : 0<s)
    (h : Bound (fun w i j=>s*M w i j) H p t) :
    Bound M H (s⁻¹*p) (s⁻¹*t) := by
  have h' := h.smul s⁻¹
  have hM : (fun w i j=>s⁻¹*(s*M w i j)) = M := by
    funext w i j
    rw [← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
  rwa [hM,abs_of_pos (inv_pos.mpr hs)] at h'

end Unscale

section GeometryMonotone

/-- Combine source Hessians by replacing each tested norm by a dominating
actual path norm. An operator split price is unaffected by that enlargement. -/
theorem Bound.enlarge_geometry {D : Type u} [Fintype D] {M : (D→I)→I→I→ℝ}
    {H K : (I→ℝ)→ℝ} {p t : ℝ} (ht : 0≤t) (hHK : ∀ z,H z≤K z)
    (h : Bound M H p t) : Bound M K p t :=
  ⟨h.1,fun i w=>(h.2 i w).trans (mul_le_mul_of_nonneg_left (hHK w) ht)⟩

/-- The numerical discrete and ideal continuous source tests can both
use their common sum of original quadratic Hessians. -/
theorem Bound.common_quadratic {D : Type u} [Fintype D] {M N : (D→I)→I→I→ℝ}
    {H K : (I→ℝ)→ℝ} {p q t u₁ : ℝ} (hH : ∀ z,0≤H z) (hK : ∀ z,0≤K z)
    (ht : 0≤t) (hu : 0≤u₁) (hM : Bound M (fun z=>Real.sqrt (H z)) p t)
    (hN : Bound N (fun z=>Real.sqrt (K z)) q u₁) :
    Bound M (fun z=>Real.sqrt (H z+K z)) p t ∧
    Bound N (fun z=>Real.sqrt (H z+K z)) q u₁ :=
  ⟨hM.enlarge_geometry ht (fun z=>Real.sqrt_le_sqrt (le_add_of_nonneg_right (hK z))),
    hN.enlarge_geometry hu (fun z=>Real.sqrt_le_sqrt (le_add_of_nonneg_left (hH z)))⟩

end GeometryMonotone

end
end ColdStartV13.ClockAllSlotMatrixProduct
#print axioms ColdStartV13.ClockAllSlotMatrixProduct.product_allSlots

#print axioms ColdStartV13.ClockAllSlotMatrixProduct.Bound.leftInverse
#print axioms ColdStartV13.ClockAllSlotMatrixProduct.Bound.rightInverse

#print axioms ColdStartV13.ClockAllSlotMatrixProduct.physicalSkew_allSlots

#print axioms ColdStartV13.ClockAllSlotMatrixProduct.bound_endpointTensor

#print axioms ColdStartV13.ClockAllSlotMatrixProduct.Bound.unscale

#print axioms ColdStartV13.ClockAllSlotMatrixProduct.Bound.common_quadratic
