import ColdStartV13.ImplicitRowTestedSlots
import ColdStartV13.ForceCumulantPullback

open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots

/-!
# Coordinate padding for physical block tensors

A tensor may have a different finite coordinate type in each
slot. Embedding each coordinate type into a common finite ambient and
padding by zero preserves every Hilbert split, without a dimension
factor. This permits physical force outputs and multiblock inputs to
be compared with the same-ambient finite row proof.
-/

namespace ColdStartV13.ImplicitRowTensorPadding

open Finset ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ForceCumulantPullback
open private ColdStartV13.ImplicitRowTensorSlots.splitFor from ColdStartV13.ImplicitRowTensorSlots
open private ColdStartV13.ForceCumulantPullback.zeroExtension from ColdStartV13.ForceCumulantPullback
open private ColdStartV13.ForceCumulantPullback.zeroExtension_on_range from ColdStartV13.ForceCumulantPullback
open private ColdStartV13.ForceCumulantPullback.zeroExtension_off_range from ColdStartV13.ForceCumulantPullback
open private ColdStartV13.ForceCumulantPullback.sum_extension_mul from ColdStartV13.ForceCumulantPullback
open private ColdStartV13.ForceCumulantPullback.zeroExtension_energy from ColdStartV13.ForceCumulantPullback

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- Orthogonal zero extension on the two matrix coordinate blocks. -/
def padMatrix (e : I↪K) (f : J↪L) (A : I→J→ℝ) : K→L→ℝ :=
  fun k l => ColdStartV13.ForceCumulantPullback.zeroExtension e
    (fun i=>ColdStartV13.ForceCumulantPullback.zeroExtension f (A i) l) k

private theorem energy_restrict_le (e : I↪K) (x : K→ℝ) : energy (x∘e)≤energy x := by
  unfold energy
  change (∑ i,x (e i)^2)≤∑ k,x k^2
  calc
    _ = ∑ k ∈ (univ : Finset I).map e,x k^2 := (sum_map _ e (fun k=>x k^2)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _=>sq_nonneg _)

/-- Padding both blocks by zeros does not increase the bilinear norm. -/
theorem splitBound_padMatrix {A : I→J→ℝ} {c : ℝ} (hc : 0≤c) (h : splitBound A c)
    (e : I↪K) (f : J↪L) :
    splitBound (padMatrix e f A) c := by
  intro x y
  have ha : action (padMatrix e f A) y =
    ColdStartV13.ForceCumulantPullback.zeroExtension e (action A (y∘f)) := by
    funext k
    by_cases hk : ∃ i,e i=k
    · obtain ⟨i,rfl⟩ := hk
      rw [ColdStartV13.ForceCumulantPullback.zeroExtension_on_range]
      unfold action
      simp only [padMatrix,ColdStartV13.ForceCumulantPullback.zeroExtension_on_range]
      exact ColdStartV13.ForceCumulantPullback.sum_extension_mul f (A i) y
    · rw [ColdStartV13.ForceCumulantPullback.zeroExtension_off_range _ _ hk]
      simp only [action,padMatrix,ColdStartV13.ForceCumulantPullback.zeroExtension_off_range _ _ hk,
        zero_mul,sum_const_zero]
  simp_rw [ha]
  have he : (∑ k,x k*ColdStartV13.ForceCumulantPullback.zeroExtension e (action A (y∘f)) k) =
    ∑ i,(x∘e) i*action A (y∘f) i := by
    simp_rw [mul_comm (x _)]
    rw [ColdStartV13.ForceCumulantPullback.sum_extension_mul]
    exact sum_congr rfl (fun i _=>mul_comm _ _)
  rw [he]
  exact (h (x∘e) (y∘f)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (energy_restrict_le e x)) hc)
       (Real.sqrt_le_sqrt (energy_restrict_le f y)) (Real.sqrt_nonneg _) (by positivity))

/-- Padding and compression give an equivalence of split budgets. -/
theorem splitBound_padMatrix_iff {A : I→J→ℝ} {c : ℝ} (hc : 0≤c)
    (e : I↪K) (f : J↪L) :
    splitBound (padMatrix e f A) c ↔ splitBound A c := by
  constructor
  · intro h
    simpa only [padMatrix,ColdStartV13.ForceCumulantPullback.zeroExtension_on_range] using
      splitBound_compress h e f
  · exact fun h=>splitBound_padMatrix hc h e f

variable {S U : Type*} {D : S→Type*} [Fintype S] [Fintype U] [∀ s,Fintype (D s)]

/-- Heterogeneous physical tensor, with an independent coordinate
type at each input or output slot. -/
abbrev MultiTensor (D : S→Type*) := ((s : S)→D s)→ℝ

/-- Simultaneous coordinate embedding. -/
def slotsEmbedding (e : ∀ s,D s↪U) : ((s : S)→D s) ↪ (S→U) where
  toFun z := fun s=>e s (z s)
  inj' := fun _ _ h=>funext (fun s=>(e s).injective (congrFun h s))

omit [Fintype S] [Fintype U] [∀ s,Fintype (D s)] in
@[simp] theorem slotsEmbedding_apply (e : ∀ s,D s↪U) (z : ∀ s,D s) (s : S) :
    slotsEmbedding e z s = e s (z s) := rfl

/-- Pad in each slot, jointly, on the product of its actual support. -/
def padTensor (e : ∀ s,D s↪U) (T : MultiTensor D) : Tensor S U :=
  ColdStartV13.ForceCumulantPullback.zeroExtension (slotsEmbedding e) T

/-- Split of a physical tensor before padding into a common ambient. -/
def multiFlatten (T : MultiTensor D) (p : S→Prop)
    (u : (s : Subtype p)→D s.1) (v : (s : {s // ¬p s})→D s.1) : ℝ :=
  T (fun s => if hs : p s then u ⟨s,hs⟩ else v ⟨s,hs⟩)

omit [Fintype U] in
/-- The ambient flattening is the orthogonal zero-padding of the
actual heterogeneous split matrix. -/
theorem flatten_padTensor (e : ∀ s,D s↪U) (T : MultiTensor D) (p : S→Prop) :
    flatten (padTensor e T) p =
      padMatrix (slotsEmbedding (fun s : Subtype p=>e s.1))
        (slotsEmbedding (fun s : {s // ¬p s}=>e s.1)) (multiFlatten T p) := by
  ext u v
  let ep := slotsEmbedding (fun s : Subtype p=>e s.1)
  let en := slotsEmbedding (fun s : {s // ¬p s}=>e s.1)
  let z := fun s=>if hs : p s then u ⟨s,hs⟩ else v ⟨s,hs⟩
  have hPos (a : (s:S)→D s) (ha : slotsEmbedding e a=z) :
      ep (fun s=>a s.1)=u := by
    funext s
    simpa [ep,z,s.property] using congrFun ha s.1
  have hNeg (a : (s:S)→D s) (ha : slotsEmbedding e a=z) :
      en (fun s=>a s.1)=v := by
    funext s
    simpa [en,z,s.property] using congrFun ha s.1
  change ColdStartV13.ForceCumulantPullback.zeroExtension (slotsEmbedding e) T z =
    ColdStartV13.ForceCumulantPullback.zeroExtension ep
      (fun i=>ColdStartV13.ForceCumulantPullback.zeroExtension en (multiFlatten T p i) v) u
  by_cases hu : ∃ a,ep a=u
  · by_cases hv : ∃ a,en a=v
    · obtain ⟨x,rfl⟩ := hu
      obtain ⟨y,rfl⟩ := hv
      have he : z=slotsEmbedding e (fun s=>if hs : p s then x ⟨s,hs⟩ else y ⟨s,hs⟩) := by
        funext s
        by_cases hs : p s <;> simp [z,ep,en,hs]
      change _=_
      rw [he]
      simp only [ColdStartV13.ForceCumulantPullback.zeroExtension_on_range,multiFlatten]
    · erw [ColdStartV13.ForceCumulantPullback.zeroExtension_off_range (slotsEmbedding e) T
        (fun h=>have ⟨a,ha⟩ := h; hv ⟨_,hNeg a ha⟩)]
      obtain ⟨x,rfl⟩ := hu
      rw [ColdStartV13.ForceCumulantPullback.zeroExtension_on_range,
        ColdStartV13.ForceCumulantPullback.zeroExtension_off_range en _ hv]
  · rw [ColdStartV13.ForceCumulantPullback.zeroExtension_off_range ep _ hu,
      ColdStartV13.ForceCumulantPullback.zeroExtension_off_range (slotsEmbedding e) T
        (fun h=>have ⟨a,ha⟩ := h; hu ⟨_,hPos a ha⟩)]

/-- All true heterogeneous splits are equivalent to the common
ambient split criterion used by the finite row theorem. -/
theorem allSplits_padTensor_iff (e : ∀ s,D s↪U) (T : MultiTensor D) {c : ℝ} (hc : 0≤c) :
    allSplits (padTensor e T) c ↔
      ∀ p : S→Prop, (∃ s,p s) → (∃ s,¬p s) → splitBound (multiFlatten T p) c := by
  classical
  constructor
  · intro h p hp hn
    have hs := h p hp hn
    unfold ColdStartV13.ImplicitRowTensorSlots.splitFor at hs
    let _ : Fintype (Subtype p→U) := Fintype.ofFinite _
    let _ : Fintype ({s // ¬p s}→U) := Fintype.ofFinite _
    have hm : splitBound (flatten (padTensor e T) p) c := hs
    rw [flatten_padTensor] at hm
    exact (splitBound_padMatrix_iff hc _ _).mp hm
  · intro h p hp hn
    unfold ColdStartV13.ImplicitRowTensorSlots.splitFor
    let _ : Fintype (Subtype p→U) := Fintype.ofFinite _
    let _ : Fintype ({s // ¬p s}→U) := Fintype.ofFinite _
    change splitBound (flatten (padTensor e T) p) c
    rw [flatten_padTensor]
    exact (splitBound_padMatrix_iff hc _ _).mpr (h p hp hn)

/-- Insert a physical coordinate into its own typed position. -/
def multiInsert (i : S) (b : D i) (x : ∀ s : {s // s≠i}, D s.1) : ∀ s,D s :=
  fun s=>if h : s=i then h.symm ▸ b else x ⟨s,h⟩

/-- Physical slot test, retaining the original coordinate type of
each other slot in the resulting tensor. -/
def multiTest (T : MultiTensor D) (i : S) (w : D i→ℝ)
    (x : ∀ s : {s // s≠i},D s.1) : ℝ :=
  ∑ k,w k*T (multiInsert i k x)

omit [Fintype S] [Fintype U] [∀ s,Fintype (D s)] in
private theorem insert_pad (e : ∀ s,D s↪U) (i : S) (b : D i)
    (x : ∀ s : {s // s≠i},D s.1) :
    (fun s=>if h:s=i then e i b else slotsEmbedding (fun s : {s // s≠i}=>e s.1) x ⟨s,h⟩) =
      slotsEmbedding e (multiInsert i b x) := by
  funext s
  by_cases hh : s=i
  · subst s
    simp [multiInsert]
  · simp [multiInsert,hh]

/-- In a padded test, only the tested coordinate is restricted.
All remaining coordinates are exactly the zero extension of the
physical tested tensor. -/
theorem testAt_padTensor (e : ∀ s,D s↪U) (T : MultiTensor D) (i : S) (w : U→ℝ) :
    testAt (padTensor e T) i w = ColdStartV13.ForceCumulantPullback.zeroExtension
      (slotsEmbedding (fun s : {s // s≠i}=>e s.1)) (multiTest T i (w∘e i)) := by
  classical
  funext y
  let ex := slotsEmbedding (fun s : {s // s≠i}=>e s.1)
  let word (b : U) := fun s=>if hs:s=i then b else y ⟨s,hs⟩
  have hrestrict (b : U) (a : ∀ s,D s) (h : slotsEmbedding e a=word b) :
      ex (fun s=>a s.1)=y := by
    funext s
    simpa [ex,word,s.property] using congrFun h s.1
  have hcoord (b : U) (a : ∀ s,D s) (h : slotsEmbedding e a=word b) : e i (a i)=b := by
    simpa [word] using congrFun h i
  change (∑ b,w b*padTensor e T (word b)) =
    ColdStartV13.ForceCumulantPullback.zeroExtension ex (multiTest T i (w∘e i)) y
  by_cases hy : ∃ x,ex x=y
  · obtain ⟨x,rfl⟩ := hy
    rw [ColdStartV13.ForceCumulantPullback.zeroExtension_on_range]
    unfold multiTest
    rw [← sum_subset (show (univ.map (e i) : Finset U)⊆univ from subset_univ _)
      (f:=fun b=>w b*padTensor e T (word b))]
    · rw [sum_map]
      apply sum_congr rfl
      intro b _
      change w (e i b)*padTensor e T (word (e i b)) =
        w (e i b)*T (multiInsert i b x)
      have he : word (e i b)=slotsEmbedding e (multiInsert i b x) := insert_pad e i b x
      rw [he,padTensor,ColdStartV13.ForceCumulantPullback.zeroExtension_on_range]
    · intro b _ hb
      have hbr : ¬∃ k,e i k=b := by simpa only [mem_map,mem_univ,true_and] using hb
      have hword : ¬∃ a,slotsEmbedding e a=word b := fun ⟨a,ha⟩=>hbr ⟨a i,hcoord b a ha⟩
      rw [padTensor,ColdStartV13.ForceCumulantPullback.zeroExtension_off_range _ _ hword,mul_zero]
  · rw [ColdStartV13.ForceCumulantPullback.zeroExtension_off_range ex _ hy]
    apply sum_eq_zero
    intro b _
    have hword : ¬∃ a,slotsEmbedding e a=word b :=
      fun ⟨a,ha⟩=>hy ⟨_,hrestrict b a ha⟩
    rw [padTensor,ColdStartV13.ForceCumulantPullback.zeroExtension_off_range _ _ hword,mul_zero]

/-- No Hilbert--Schmidt factor is incurred by padding, and no norm
is taken of any coordinate outside the true physical blocks. -/
theorem hsNorm_testAt_padTensor (e : ∀ s,D s↪U) (T : MultiTensor D) (i : S) (w : U→ℝ) :
    hsNorm (testAt (padTensor e T) i w) = Real.sqrt (energy (multiTest T i (w∘e i))) := by
  rw [testAt_padTensor,hsNorm,ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm,
    ColdStartV13.ForceCumulantPullback.zeroExtension_energy]

/-- All anisotropic physical tests are equivalent to all padded
ambient tests evaluated against the restricted geometry. -/
theorem allTests_padTensor_iff (e : ∀ s,D s↪U) (T : MultiTensor D)
    (G : ∀ i,(D i→ℝ)→ℝ) (c : ℝ) :
    allTests (padTensor e T) (fun i w=>G i (w∘e i)) c ↔
      ∀ i w,Real.sqrt (energy (multiTest T i w))≤c*G i w := by
  constructor
  · intro h i w
    let W := ColdStartV13.ForceCumulantPullback.zeroExtension (e i) w
    have he : W∘e i=w := funext (ColdStartV13.ForceCumulantPullback.zeroExtension_on_range _ _)
    have hh := h i W
    change _ ≤ c*G i (W∘e i) at hh
    rwa [hsNorm_testAt_padTensor,he] at hh
  · intro h i w
    rw [hsNorm_testAt_padTensor]
    exact h i _

end
end ColdStartV13.ImplicitRowTensorPadding
