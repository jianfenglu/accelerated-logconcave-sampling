import ColdStartV13.VisitTerminalTreePrice
namespace ColdStartV13.VisitTerminalCenterStep
open ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitTerminalTreePrice
open scoped NNReal
noncomputable section
variable {X E:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
def weigh (a b:ℝ) : (E×E)→L[ℝ]E := a • ContinuousLinearMap.fst ℝ _ _ + b • ContinuousLinearMap.snd ℝ _ _
theorem weigh_norm (a b:ℝ) {r:ℝ≥0} (ha:|a|≤(r:ℝ)) (hb:|b|≤(r:ℝ)) : ‖weigh (E:=E) a b‖≤2*(r:ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity); intro x
  change ‖a • x.1+b • x.2‖≤_
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,two_mul,add_mul]
  apply add_le_add
  · exact mul_le_mul ha (by exact le_max_left _ _) (norm_nonneg _) r.coe_nonneg
  · exact mul_le_mul hb (by exact le_max_right _ _) (norm_nonneg _) r.coe_nonneg
/-- Each next center is raw center plus an affine read plus its nonlinear error.
Both read coefficients are at most the local radius: D² pays no inverse radius. -/
theorem step (C:X→E) (R:X→E×E) (φ:E×(E×E)→E×E) (a b:ℝ) {r B L M:ℝ≥0}
    (hr:0<r) (hr1:r≤1) (ha:|a|≤(r:ℝ)) (hb:|b|≤(r:ℝ))
    (hC:Price C L M) (hR:Price R 1 0) (hf:Price φ B (6*B/r)) :
    Price (fun x=>C x + a • (R x+φ (C x,R x)).1 + b • (R x+φ (C x,R x)).2)
      (L+2+2*B*max L 1) (M+2*B*M+12*B*(max L 1)^2) := by
  let T := weigh (E:=E) a b
  have ht : Price T (2*r) 0 := Price.linear _ (weigh_norm a b ha hb)
  have hh : Price (fun x=>(C x,R x)) (max L 1) M := by simpa using pair hC hR
  have hn := ht.comp (hf.comp hh)
  have hlin := ht.comp hR
  have hA := (hC.add hlin).add hn
  have he : (fun x=>C x + a • (R x+φ (C x,R x)).1 + b • (R x+φ (C x,R x)).2)=
      C+T∘R+T∘φ∘(fun x=>(C x,R x)) := by
    funext x
    change _=C x+(a • (R x).1+b • (R x).2)+(a • (φ (C x,R x)).1+b • (φ (C x,R x)).2)
    simp only [Prod.fst_add,Prod.snd_add,smul_add]; abel
  rw [he]
  apply hA.enlarge
  · simp only [mul_one]
    have h₂ : 2*r≤2 := mul_le_of_le_one_right zero_le hr1
    exact add_le_add (add_le_add (le_refl L) h₂) ((mul_le_mul_of_nonneg_right h₂ (show 0≤B*max L 1 from zero_le)).trans_eq (by ring))
  · simp only [mul_zero,zero_mul,add_zero]
    have heq : 2*r*(B*M+(6*B/r)*(max L 1)^2) = 2*r*(B*M)+12*B*(max L 1)^2 := by
      field_simp; ring
    rw [heq]
    have h₂ : 2*r≤2 := mul_le_of_le_one_right zero_le hr1
    calc
      _ ≤ M+(2*(B*M)+12*B*(max L 1)^2) := add_le_add (le_refl _) (add_le_add (mul_le_mul_of_nonneg_right h₂ (show 0≤B*M from zero_le)) (le_refl _))
      _ = _ := by ring
end
end ColdStartV13.VisitTerminalCenterStep
#print axioms ColdStartV13.VisitTerminalCenterStep.step
