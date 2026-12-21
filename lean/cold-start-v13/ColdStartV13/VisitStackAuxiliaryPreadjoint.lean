import ColdStartV13.VisitFreshPairForce

namespace ColdStartV13.VisitStackAuxiliaryPreadjoint
open Set ContinuousLinearMap
open scoped ContDiff
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "B" => X×X
local notation "Y" => X×B

def gainRead (g₁ g₂ : ℝ) : B→L[ℝ]X :=
  g₁ • ContinuousLinearMap.fst ℝ X X+g₂ • ContinuousLinearMap.snd ℝ X X

def along (b₁ b₂ : ℝ) : X→L[ℝ]B :=
  (b₁ • ContinuousLinearMap.id ℝ X).prod (b₂ • ContinuousLinearMap.id ℝ X)

def preadjoint (r g₁ g₂ : ℝ) (Θ : B→B) (Q : X→X) (x Q₀ : X) (z : B) : Y :=
  let q := Q (x+r • gainRead g₁ g₂ (Θ z))
  (q-Q₀,r⁻¹ • (Θ z-z)+along g₁ g₂ q)

/-- Exact D_A of the actual arbitrary-grid-gain preadjoint, with
the handwritten radius cancellation before applying the tested norm. -/
theorem derivative (r g₁ g₂ : ℝ) (Θ : B→B) (Q : X→X) (x Q₀ : X) (z v : B)
    (hΘ : DifferentiableAt ℝ Θ z)
    (hQ : DifferentiableAt ℝ Q (x+r • gainRead g₁ g₂ (Θ z))) :
    let J := fderiv ℝ Θ z
    let H := fderiv ℝ Q (x+r • gainRead g₁ g₂ (Θ z))
    let q := H (r • gainRead g₁ g₂ (J v))
    fderiv ℝ (preadjoint r g₁ g₂ Θ Q x Q₀) z v =
      (q,r⁻¹ • (J v-v)+along g₁ g₂ q) := by
  intro J H q
  let S := r • gainRead (X:=X) g₁ g₂
  have hC₀ := (S.hasFDerivAt.comp z hΘ.hasFDerivAt).const_add x
  have hC : HasFDerivAt (fun w => x+r • gainRead g₁ g₂ (Θ w)) (S.comp J) z := by
    simpa only [Function.comp_apply,smul_apply,S,J] using hC₀
  have hq := hQ.hasFDerivAt.comp z hC
  have hL := hq.sub_const Q₀
  have hR := ((hΘ.hasFDerivAt.sub (hasFDerivAt_id z)).const_smul r⁻¹).add
    ((along g₁ g₂).hasFDerivAt.comp z hq)
  exact congrArg (fun w : B→L[ℝ]Y=>w v) (hL.prodMk hR).fderiv

/-- This is the literal testing split used by the manuscript. At any
actual signed gain the fresh price is separate, but the only new
first derivative-cost leaf is H_out on the carried energy vector. -/
theorem tested_split (r g₁ g₂ b₁ b₂ : ℝ) (Θ : B→B) (Q : X→X) (x Q₀ : X) (z w : B)
    (hΘ : DifferentiableAt ℝ Θ z)
    (hQ : DifferentiableAt ℝ Q (x+r • gainRead g₁ g₂ (Θ z))) (u : X)
    (hw : w=along b₁ b₂ u) :
    let J := fderiv ℝ Θ z
    let H := fderiv ℝ Q (x+r • gainRead g₁ g₂ (Θ z))
    let E := J w-w
    let q := (r*(g₁*b₁+g₂*b₂)) • H u + H (r • gainRead g₁ g₂ E)
    fderiv ℝ (preadjoint r g₁ g₂ Θ Q x Q₀) z w=
      (q,r⁻¹ • E+along g₁ g₂ q) := by
  intro J H E q
  have hE : J w=w+E := by dsimp only [E]; abel
  have hG : gainRead g₁ g₂ w=(g₁*b₁+g₂*b₂) • u := by
    rw [hw]
    change g₁ • (b₁ • u)+g₂ • (b₂ • u)=_
    rw [smul_smul,smul_smul,add_smul]
  have hq : H (r • gainRead g₁ g₂ (J w))=q := by
    rw [hE,map_add,hG,smul_add,map_add,smul_smul,map_smul]
  exact (derivative r g₁ g₂ Θ Q x Q₀ z w hΘ hQ).trans
    (congrArg (fun a : X=>(a,r⁻¹ • E+along g₁ g₂ a)) hq)

/-- Quantitative arbitrary-gain preadjoint after the actual Hstar
leaf has been placed on u. The radius lost in the price is exactly
cancelled by the tested fixed-center displacement. -/
theorem tested_bound {r a b : ℝ} (hr : 0<r) (hr₁ : r≤1) (_ha : 0≤a) (ha₁ : a≤1) (hb : 0≤b)
    (g₁ g₂ b₁ b₂ : ℝ) (hg₁ : |g₁|≤1) (hg₂ : |g₂|≤1)
    (hb₁ : |b₁|≤1) (hb₂ : |b₂|≤1)
    (Θ : B→B) (Q : X→X) (x Q₀ : X) (z : B) (u : X)
    (hΘ : DifferentiableAt ℝ Θ z)
    (hQ : DifferentiableAt ℝ Q (x+r • gainRead g₁ g₂ (Θ z))) :
    let w := along b₁ b₂ u
    let H := fderiv ℝ Q (x+r • gainRead g₁ g₂ (Θ z))
    ‖H‖≤a → ‖H u‖≤b → ‖fderiv ℝ Θ z w-w‖≤r*b →
    ‖fderiv ℝ (preadjoint r g₁ g₂ Θ Q x Q₀) z w‖≤5*b := by
  intro w H hH hHu hJ
  let E := fderiv ℝ Θ z w-w
  let q := (r*(g₁*b₁+g₂*b₂)) • H u + H (r • gainRead g₁ g₂ E)
  have hg (v : B) : ‖gainRead g₁ g₂ v‖≤2*‖v‖ := by
    change ‖g₁ • v.1+g₂ • v.2‖≤_
    calc
      _ ≤ ‖g₁ • v.1‖+‖g₂ • v.2‖ := norm_add_le _ _
      _ = |g₁| * ‖v.1‖+|g₂| * ‖v.2‖ := by simp only [norm_smul,Real.norm_eq_abs]
      _ ≤ 1*‖v‖+1*‖v‖ := add_le_add
        (mul_le_mul hg₁ (norm_fst_le v) (norm_nonneg _) zero_le_one)
        (mul_le_mul hg₂ (norm_snd_le v) (norm_nonneg _) zero_le_one)
      _ = _ := by ring
  have hc : |g₁*b₁+g₂*b₂|≤2 := calc
    _ ≤ |g₁*b₁|+|g₂*b₂| := abs_add_le _ _
    _ = |g₁| * |b₁|+|g₂| * |b₂| := by simp only [abs_mul]
    _ ≤ 1*1+1*1 := add_le_add
      (mul_le_mul hg₁ hb₁ (abs_nonneg _) zero_le_one)
      (mul_le_mul hg₂ hb₂ (abs_nonneg _) zero_le_one)
    _ = _ := by norm_num
  have hq₁ : ‖(r*(g₁*b₁+g₂*b₂)) • H u‖≤2*b := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hr]
    exact mul_le_mul (by nlinarith [mul_le_mul hr₁ hc (abs_nonneg _) zero_le_one])
      hHu (norm_nonneg _) (by norm_num)
  have hq₂ : ‖H (r • gainRead g₁ g₂ E)‖≤2*b := calc
    _ ≤ ‖H‖*‖r • gainRead g₁ g₂ E‖ := H.le_opNorm _
    _ ≤ 1*‖r • gainRead g₁ g₂ E‖ :=
      mul_le_mul_of_nonneg_right (hH.trans ha₁) (norm_nonneg _)
    _ = r*‖gainRead g₁ g₂ E‖ := by rw [one_mul,norm_smul,Real.norm_of_nonneg hr.le]
    _ ≤ 1*(2*‖E‖) := mul_le_mul hr₁ (hg E) (norm_nonneg _) zero_le_one
    _ = 2*‖E‖ := one_mul _
    _ ≤ 2*b := mul_le_mul_of_nonneg_left
      (hJ.trans (mul_le_of_le_one_left hb hr₁)) (by norm_num)
  have hq : ‖q‖≤4*b := (norm_add_le _ _).trans ((add_le_add hq₁ hq₂).trans_eq (by ring))
  have hp : ‖r⁻¹ • E‖≤b := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (mul_le_mul_of_nonneg_left hJ (inv_nonneg.mpr hr.le)).trans_eq (by field_simp)
  have hAlong : ‖along g₁ g₂ q‖≤‖q‖ := by
    change ‖(g₁ • q,g₂ • q)‖≤_
    rw [Prod.norm_def,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (mul_le_of_le_one_left (norm_nonneg _) hg₁)
      (mul_le_of_le_one_left (norm_nonneg _) hg₂)
  rw [tested_split r g₁ g₂ b₁ b₂ Θ Q x Q₀ z w hΘ hQ u rfl,Prod.norm_def]
  exact max_le (hq.trans (by linarith))
    ((norm_add_le _ _).trans ((add_le_add hp (hAlong.trans hq)).trans_eq (by ring)))

end
end ColdStartV13.VisitStackAuxiliaryPreadjoint
#print axioms ColdStartV13.VisitStackAuxiliaryPreadjoint.derivative
#print axioms ColdStartV13.VisitStackAuxiliaryPreadjoint.tested_split
#print axioms ColdStartV13.VisitStackAuxiliaryPreadjoint.tested_bound
