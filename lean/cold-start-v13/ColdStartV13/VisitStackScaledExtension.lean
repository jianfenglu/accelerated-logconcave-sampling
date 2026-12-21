import ColdStartV13.VisitStackDisplacement
import ColdStartV13.VisitStackVaryingPrice

namespace ColdStartV13.VisitStackScaledExtension
open ColdStartV13.VisitStackDisplacement
open scoped NNReal
noncomputable section
variable {S X B : Type*} [NormedAddCommGroup S] [NormedAddCommGroup X] [NormedAddCommGroup B]

def scaledExtend (e : S→S) (C : S→X) (f : X×B→B) (z : S×B) : S×B :=
  (e z.1,f (C (e z.1),z.2))

/-- Appending a genuine single observed block in scaled coordinates
uses one maximum, not the product of whole chart Lipschitz constants.
The previous prefix scale and the new block scale can be unequal. -/
theorem append_displacement
    (e : S→S) (C : S→X) (f : X×B→B) {a b c : NNReal}
    (he : LipschitzWith a (displacement e))
    (hC : LipschitzWith c C)
    (hf : LipschitzWith b (fun z : X×B=>f z-z.2)) :
    LipschitzWith (max a (b*max (c*(1+a)) 1)) (displacement (scaledExtend e C f)) := by
  have he1 := map_lip_of_displacement he
  have hp := he1.comp (LipschitzWith.prod_fst (α:=S) (β:=B))
  have ht := (hC.comp hp).prodMk (LipschitzWith.prod_snd (α:=S) (β:=B))
  have hs := (he.comp (LipschitzWith.prod_fst (α:=S) (β:=B))).prodMk (hf.comp ht)
  change LipschitzWith _ (fun z : S×B=>(e z.1-z.1,f (C (e z.1),z.2)-z.2))
  simpa only [mul_one,Function.comp_def,displacement] using hs

/-- If an observed-center read on the earlier scaled rows costs C,
then a prefix with distortion below one costs at most 2C for the
new local raw displacement. This uniform form closes induction
without worsening the bound exponentially with depth. -/
theorem append_common
    (e : S→S) (C : S→X) (f : X×B→B) {a b c T : NNReal}
    (he : LipschitzWith a (displacement e))
    (hC : LipschitzWith c C) (hf : LipschitzWith b (fun z : X×B=>f z-z.2))
    (ha : a≤1) (hc : 1≤c) (ht₁ : a≤T) (ht₂ : b*(2*c)≤T) :
    LipschitzWith T (displacement (scaledExtend e C f)) := by
  apply (append_displacement e C f he hC hf).weaken
  apply max_le ht₁
  refine (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (show 0≤b from zero_le)).trans ht₂
  · rw [mul_comm (2:NNReal) c]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_add_one_eq_two] using add_le_add (le_refl 1) ha) (show 0≤c from zero_le)
  · calc
      1 ≤ c := hc
      _ ≤ 2*c := by simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:NNReal)≤2 by norm_num) (show 0≤c from zero_le)

/-- Raw length/q-priced read, not the scaled update, for the same
appended row and same actual prefix noise. -/
theorem appended_read_displacement
    {Y : Type*} [NormedAddCommGroup Y]
    (e : S→S) (C : S→X) (f : X×B→Y) {a b c : NNReal}
    (he : LipschitzWith a (displacement e)) (hC : LipschitzWith c C)
    (hf : LipschitzWith b f) :
    LipschitzWith (b*max (c*(1+a)) 1) (fun z : S×B=>f (C (e z.1),z.2)) := by
  have he1 := map_lip_of_displacement he
  have ht := (hC.comp (he1.comp (LipschitzWith.prod_fst (α:=S) (β:=B)))).prodMk
      (LipschitzWith.prod_snd (α:=S) (β:=B))
  simpa only [mul_one,Function.comp_def] using hf.comp ht

#print axioms append_displacement
#print axioms append_common
#print axioms appended_read_displacement
end
end ColdStartV13.VisitStackScaledExtension
