import ColdStartV13.VisitStackAffineCenter

namespace ColdStartV13.VisitStackVaryingPrice
open ColdStartV13.VisitStackDisplacement
open scoped NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

def maps (xs : List ((E→E)×NNReal)) : List (E→E) := xs.map Prod.fst
def scaleProduct (xs : List ((E→E)×NNReal)) : NNReal := (xs.map (fun y => 1+y.2)).prod
def stageSum (xs : List ((E→E)×NNReal)) : NNReal := (xs.map Prod.snd).sum

omit [NormedAddCommGroup E] in
theorem one_le_scaleProduct (xs : List ((E→E)×NNReal)) : 1 ≤ scaleProduct xs := by
  induction xs with
  | nil => simp [scaleProduct]
  | cons a as ih =>
    change 1 ≤ (1+a.2)*scaleProduct as
    exact (le_add_of_nonneg_right zero_le).trans (le_mul_of_one_le_right zero_le ih)

theorem stack_varying_lip (xs : List ((E→E)×NNReal))
    (h : ∀ x∈xs, LipschitzWith x.2 (displacement x.1)) :
    LipschitzWith (scaleProduct xs-1) (displacement (stack (maps xs))) := by
  induction xs with
  | nil => simp [maps,scaleProduct,stack,displacement]
  | cons a as ih =>
    have hhead := h a List.mem_cons_self
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have hS := map_lip_of_displacement hrest
    have hp := one_le_scaleProduct as
    have ht := one_le_scaleProduct (a::as)
    have he : 1+(scaleProduct as-1) = scaleProduct as := by
      rw [add_comm,tsub_add_cancel_of_le hp]
    rw [he] at hS
    have hG := (hhead.comp hS).add hrest
    have hj : a.2*scaleProduct as+(scaleProduct as-1) = scaleProduct (a::as)-1 := by
      apply NNReal.eq
      rw [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_sub hp,NNReal.coe_sub ht]
      change (a.2:ℝ)*(scaleProduct as:ℝ) + ((scaleProduct as:ℝ)-1) =
        ((1+(a.2:ℝ))*(scaleProduct as:ℝ))-1
      ring
    rw [hj] at hG
    convert hG using 1
    funext x
    change a.1 (stack (maps as) x)-x =
      (a.1 (stack (maps as) x)-stack (maps as) x)+(stack (maps as) x-x)
    abel

omit [NormedAddCommGroup E] in
theorem scaleProduct_le_exp (xs : List ((E→E)×NNReal)) :
    (scaleProduct xs:ℝ) ≤ Real.exp (stageSum xs) := by
  induction xs with
  | nil => simp [scaleProduct,stageSum]
  | cons a as ih =>
    change (1+(a.2:ℝ))*(scaleProduct as:ℝ) ≤ Real.exp ((a.2:ℝ)+stageSum as)
    rw [Real.exp_add]
    have ha : 1+(a.2:ℝ) ≤ Real.exp (a.2:ℝ) := by simpa only [add_comm] using Real.add_one_le_exp (a.2:ℝ)
    exact mul_le_mul ha ih (NNReal.coe_nonneg _) (Real.exp_nonneg _)

/-- Varying per-row costs add until their total is at most one;
no accumulated product of coarse Lipschitz constants. -/
theorem small_total_lip (xs : List ((E→E)×NNReal))
    (h : ∀ x∈xs, LipschitzWith x.2 (displacement x.1))
    (hs : stageSum xs ≤ 1) :
    LipschitzWith (2*stageSum xs) (displacement (stack (maps xs))) := by
  apply (stack_varying_lip xs h).weaken
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_sub (one_le_scaleProduct xs),NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_one]
  have hsg : 0 ≤ (stageSum xs:ℝ) := (stageSum xs).coe_nonneg
  have hs' : (stageSum xs:ℝ) ≤ 1 := by exact_mod_cast hs
  have hk := Real.abs_exp_sub_one_le (show |(stageSum xs:ℝ)| ≤ 1 by rwa [abs_of_nonneg hsg])
  rw [abs_of_nonneg hsg,abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hsg))] at hk
  linarith only [scaleProduct_le_exp xs,hk]

#print axioms stack_varying_lip
#print axioms small_total_lip
end
end ColdStartV13.VisitStackVaryingPrice
