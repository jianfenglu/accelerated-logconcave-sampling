import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainPhysicalWCoeff
import ColdStartV13.VisitStackWholeTreeTestedRows

namespace ColdStartV13.V0808GainFullRowPay
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeChronologicalBridge (dArray full_energy dArray_slice)
open ColdStartV13.VisitStackWholeTreeTestedRows (row_test)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.V0808GainPhysicalWCoeff (firstC)
open scoped ENNReal BigOperators
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "S" => State d m

private theorem regroup {q a c : ℝ} {n : ℕ} (ha : 0≤a) (hc : 0≤c) (hc₄ : c≤4) (G : ℝ≥0∞) :
    ENNReal.ofReal (firstC q a n*c)*(((n+1:ℕ):ℝ≥0∞)*G)≤
      ENNReal.ofReal (4*firstC q a n*((n:ℝ)+1))*G := by
  have h₀ : 0≤firstC q a n := by unfold firstC; positivity
  have hn : (0:ℝ)≤(n:ℝ)+1 := by positivity
  have hCast : (((n+1:ℕ):ℝ≥0∞))=ENNReal.ofReal ((n:ℝ)+1) := by
    calc
      _=ENNReal.ofReal (((n+1:ℕ):ℝ)) := (ENNReal.ofReal_natCast (n+1)).symm
      _=_ := congrArg ENNReal.ofReal (by simp only [Nat.cast_add,Nat.cast_one])
  calc
    _=(ENNReal.ofReal (firstC q a n*c)*(((n+1:ℕ):ℝ≥0∞)))*G := (mul_assoc _ _ _).symm
    _=ENNReal.ofReal ((firstC q a n*c)*((n:ℝ)+1))*G := by
      rw [hCast,←ENNReal.ofReal_mul (mul_nonneg h₀ hc)]
    _≤_ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hc₄ h₀).trans_eq (mul_comm _ _)) hn)) (by positivity)


theorem pre {n : ℕ} {q a c W H : ℝ} (ha : 0≤a) (h : 0≤c) (hc : c≤4) (G : ℝ≥0∞)
    (hp : W≤firstC q a n*c*H) (hH : ENNReal.ofReal H≤((n+1:ℕ):ℝ≥0∞)*G) :
    ENNReal.ofReal W≤ENNReal.ofReal (4*firstC q a n*((n:ℝ)+1))*G := by
  have hf : 0≤firstC q a n := by unfold firstC; positivity
  calc
    _≤ENNReal.ofReal (firstC q a n*c*H) := ENNReal.ofReal_le_ofReal hp
    _=ENNReal.ofReal (firstC q a n*c)*ENNReal.ofReal H := ENNReal.ofReal_mul (mul_nonneg hf h)
    _≤_ := (mul_le_mul_of_nonneg_left hH (by positivity)).trans (regroup ha h hc G)

private theorem first_mono {q a : ℝ} (ha : 0≤a) {n N : ℕ} (hN : n≤N) :
    firstC q a n≤firstC q a N := by
  have hn : (n:ℝ)≤N := by exact_mod_cast hN
  unfold firstC
  refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) (by linarith only [hn]) 2)
    (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hn])
      (by norm_num)) (sq_nonneg _)) ha

/-- Untouched array slots contribute exactly zero to the original
full W, because their literal physical output is unchanged. -/
theorem off (C : S≃S) (hC : Differentiable ℝ C) (k : Fin m)
    (hOff : ∀ y,readBlock k (C y).2=readBlock k y.2)
    (y : S) (b : Fin m→ℝ) (z : X) :
    readBlock k (dArray C y (lift b z)-lift b z)=0 := by
  let E := Equiv.refl S
  have hE : Differentiable ℝ E := differentiable_id
  have h := row_test C E hC hE k hOff y b z
  have hD : dArray E y=ContinuousLinearMap.id ℝ (ArraySpace m d) := by
    rw [dArray_slice E hE]
    exact fderiv_id
  rw [h,hD,ContinuousLinearMap.id_apply,sub_self,map_zero]

/-- Pay all ambient W coordinates with the common original retained
table price. Different physical ancestry lengths are allowed, and no
ambient column-to-operator norm shortcut loses a dimension factor. -/
theorem actual (m' : ℕ) {q a : ℝ} (hb : 2≤q⁻¹) (ha : 0≤a)
    (hm : (m:ℝ)≤q⁻¹) (hN : (m':ℝ)≤q⁻¹) (V : ArraySpace m d) (H : ℝ≥0∞)
    (hRow : ∀k : Fin m,∃ n≤m',
      ENNReal.ofReal (‖readBlock k V‖^2)≤
        ENNReal.ofReal (4*firstC q a n*((n:ℝ)+1))*H) :
    ENNReal.ofReal (‖V‖^2)≤ENNReal.ofReal (q⁻¹^100*a)*H := by
  let A := 4*firstC q a m'*((m':ℝ)+1)
  have hA : 0≤A := by dsimp only [A]; unfold firstC; positivity
  have ht (k : Fin m) : ENNReal.ofReal (‖readBlock k V‖^2)≤ENNReal.ofReal A*H := by
    obtain ⟨n,hn,h⟩ := hRow k
    have hn' : (n:ℝ)≤m' := by exact_mod_cast hn
    have hf : 0≤4*firstC q a m' := by
      apply mul_nonneg (by norm_num)
      unfold firstC
      exact mul_nonneg (mul_nonneg (by positivity) ha) (sq_nonneg _)
    have hM : 4*firstC q a n*((n:ℝ)+1)≤A :=
      mul_le_mul (mul_le_mul_of_nonneg_left (first_mono ha hn) (by norm_num))
        (add_le_add hn' le_rfl) (by positivity) hf
    exact h.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hM) (by positivity))
  have hPrice := V0808GainPhysicalWCoeff.actual hb ha hm hN
  have hProd : (m:ℝ)*A≤q⁻¹^100*a := by
    calc
      _=4*(m:ℝ)*((m':ℝ)+1)*firstC q a m' := by dsimp only [A]; ring
      _≤_ := hPrice
  rw [full_energy,ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg ‖readBlock i V‖)]
  calc
    _≤∑ _ : Fin m,ENNReal.ofReal A*H := Finset.sum_le_sum (fun i _=>ht i)
    _=(m:ℝ≥0∞)*(ENNReal.ofReal A*H) := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _=ENNReal.ofReal ((m:ℝ)*A)*H := by
      rw [ENNReal.ofReal_mul (by positivity : 0≤(m:ℝ)),ENNReal.ofReal_natCast,mul_assoc]
    _≤_ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hProd) (by positivity)


/-- A genuine complete term of the global W sum is recovered from the same raw location of the selected source chart, pointwise before integration. -/
theorem coordinate (E F : S≃S) (hE : Differentiable ℝ E) (hF : Differentiable ℝ F)
    (k : Fin m) (hrow : ∀ y,readBlock k (E y).2=readBlock k (F y).2)
    (raw : S) (b : Fin m→ℝ) (z : X) :
    ‖readBlock k (dArray E raw (lift b z)-lift b z)‖^2≤‖dArray F raw (lift b z)-lift b z‖^2 := by
  rw [row_test E F hE hF k hrow raw b z]
  let A : ArraySpace m d := dArray F raw (lift b z)-lift b z
  change ‖readBlock k A‖^2≤‖A‖^2
  have hsum : ‖readBlock k A‖^2 ≤ ∑ j : Fin m, ‖readBlock j A‖^2 :=
    Finset.single_le_sum (fun (j : Fin m) _=>sq_nonneg (‖readBlock j A‖ : ℝ))
      (Finset.mem_univ k)
  exact hsum.trans_eq (full_energy A).symm

end
end ColdStartV13.V0808GainFullRowPay
#print axioms ColdStartV13.V0808GainFullRowPay.pre
#assert_standard_axioms ColdStartV13.V0808GainFullRowPay.pre
#print axioms ColdStartV13.V0808GainFullRowPay.off
#assert_standard_axioms ColdStartV13.V0808GainFullRowPay.off
#print axioms ColdStartV13.V0808GainFullRowPay.actual
#assert_standard_axioms ColdStartV13.V0808GainFullRowPay.actual
#print axioms ColdStartV13.V0808GainFullRowPay.coordinate
#assert_standard_axioms ColdStartV13.V0808GainFullRowPay.coordinate
