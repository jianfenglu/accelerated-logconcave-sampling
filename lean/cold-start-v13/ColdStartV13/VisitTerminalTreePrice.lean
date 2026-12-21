import ColdStartV13.VisitTerminalAllLayers
import ColdStartV13.VisitStackActualAncestralPrice
namespace ColdStartV13.VisitTerminalTreePrice
open ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitTerminalAllLayers
noncomputable section
open scoped NNReal
variable {D S B Z : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup B] [NormedSpace ℝ B]
 [NormedAddCommGroup Z] [NormedSpace ℝ Z]
theorem pair {f:D→S} {g:D→B} {L l M m:ℝ≥0} (hf:Price f L M) (hg:Price g l m) :
    Price (fun x=>(f x,g x)) (max L l) (max M m) := by
  refine ⟨hf.diff.prodMk hg.diff,hf.lip.prodMk hg.lip,?_⟩
  have hd (x:D) := ((hf.diff x).hasFDerivAt.prodMk (hg.diff x).hasFDerivAt).fderiv
  refine LipschitzWith.of_dist_le_mul (fun x y=>?_ )
  rw [dist_eq_norm,dist_eq_norm,hd,hd]
  have he (A C:D→L[ℝ]S) (B' D':D→L[ℝ]B) : A.prod B'-C.prod D'=(A-C).prod (B'-D') := rfl
  rw [he,ContinuousLinearMap.opNorm_prod,Prod.norm_def]
  exact max_le ((hf.dlip.norm_sub_le x y).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) (norm_nonneg _)))
    ((hg.dlip.norm_sub_le x y).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right _ _)) (norm_nonneg _)))
variable {I:Type*} [Fintype I]
theorem priced_pi {g:I→D→B} (hg:∀i,Priced (g i)) : Priced (fun x i=>g i x) := by
  choose L M H using hg
  exact ⟨Finset.univ.sup L,Finset.univ.sup M,Price.pi' (fun i=>(H i).enlarge (Finset.le_sup (Finset.mem_univ i)) (Finset.le_sup (Finset.mem_univ i)))⟩
def select (lvl:I→ℕ) (k:ℕ) : Bank S I B→L[ℝ]Bank S I B :=
  (ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.pi (fun j=>if lvl j<k then
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _) else 0))
omit [Fintype I] in
theorem select_eq (lvl:I→ℕ) (k:ℕ) (x:Bank S I B) : select lvl k x=earlier lvl k x := by
  refine Prod.ext rfl ?_; funext j
  by_cases h:lvl j<k <;> simp [select,earlier,h]
theorem select_norm (lvl:I→ℕ) (k:ℕ) : ‖select (S:=S) (B:=B) lvl k‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [select_eq,one_mul,Prod.norm_def]
  refine max_le (by exact le_max_left _ _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j=>?_))
  change ‖if lvl j<k then x.2 j else 0‖≤‖x‖
  split_ifs
  · exact (norm_le_pi_norm x.2 j).trans (by exact le_max_right _ _)
  · simp
theorem read_norm (i:I) : ‖(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:I=>B) i).comp
    (ContinuousLinearMap.snd ℝ S (I→B))‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro x
  exact (norm_le_pi_norm x.2 i).trans (by rw [one_mul]; exact le_max_right _ _)
theorem base_norm : ‖ContinuousLinearMap.fst ℝ S (I→B)‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro x
  rw [one_mul]; exact le_max_left _ _
/-- Per depth in the sup-row bank: max over siblings, never number of siblings or a
product over them. L,M are center costs; U,V are joint (center, own block) chart costs. -/
theorem price_layer (lvl:I→ℕ) (c:I→Bank S I B→Z) (f:I→Z→B→B) {L M U V:ℝ≥0}
    (hc:∀i,Price (c i) L M) (hf:∀i,Price (Function.uncurry (f i)) U V) (k:ℕ) :
    let a := max L 1
    let b := max 1 (U*a)
    let h := U*M+V*a^2
    Price (setLayer lvl c f k) b h := by
  intro a b h
  have hp : Price (earlier (S:=S) (B:=B) lvl k) 1 0 := by
    rw [← funext (select_eq (S:=S) (B:=B) lvl k)]
    exact Price.linear _ (select_norm _ _)
  have hr (i:I) : Price (fun x:Bank S I B=>x.2 i) 1 0 := Price.linear ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:I=>B) i).comp (ContinuousLinearMap.snd ℝ S (I→B))) (read_norm (S:=S) (B:=B) i)
  have hh (i:I) : Price (fun x:Bank S I B=>(setLayer lvl c f k x).2 i) b h := by
    by_cases hI:lvl i=k
    · have hci : Price ((c i) ∘ earlier lvl k) L M := by simpa using (hc i).comp hp
      have hpair : Price (fun x:Bank S I B=>(c i (earlier lvl k x),x.2 i)) a M := by simpa [a] using pair hci (hr i)
      have H := (hf i).comp hpair
      simpa [setLayer,hI,h,Function.comp_def] using H.enlarge (le_max_right 1 _) le_rfl
    · simpa [setLayer,hI] using (hr i).enlarge (le_max_left 1 (U*a)) (bot_le : 0≤h)
  have h0 : Price (Prod.fst : Bank S I B→S) 1 0 := Price.linear (ContinuousLinearMap.fst ℝ S (I→B)) (base_norm (I:=I) (S:=S) (B:=B))
  have H := pair h0 (Price.pi' hh)
  change Price (fun x:Bank S I B=>(x.1,fun i=>(setLayer lvl c f k x).2 i)) b h
  simpa [b] using H
end
end ColdStartV13.VisitTerminalTreePrice
#print axioms ColdStartV13.VisitTerminalTreePrice.price_layer
