import ColdStartV13.VisitFejerCumulative
import ColdStartV13.VisitFejerCosSeries
import ColdStartV13.VisitPathComparisonScalar
namespace ColdStartV13.VisitActualFejerDiscrepancy
open Set MeasureTheory Finset Real
open scoped ENNReal
open ColdStartV13.Quadrature ColdStartV13.VisitFejerSpacing ColdStartV13.VisitFejerWeightError
open ColdStartV13.VisitFejerCosSeries ColdStartV13.VisitFejerCumulative ColdStartV13.VisitPathComparisonScalar
noncomputable section
set_option maxHeartbeats 850000
def ν (n : ℕ) : Measure ℝ :=
  ∑ i∈range (order n+1),ENNReal.ofReal (fejer n i/2) • Measure.dirac (node (order n) i/2)

theorem cdf_eq (n : ℕ) (t : ℝ) : (ν n).real (Icc 0 t)=cdf n (2*t)/2 := by
  unfold ν cdf
  rw [measureReal_def]
  rw [Measure.finsetSum_apply _ _ _,ENNReal.toReal_sum]
  · rw [sum_div]
    apply sum_congr rfl
    intro i hi
    have hn : 0≤node (order n) i := by
      have h := ordered (order_pos n) (Nat.zero_le i) (by have h:=mem_range.mp hi;omega)
      rwa [node0] at h
    have he : node (order n) i/2 ∈ Icc 0 t ↔ node (order n) i≤2*t := by
      change 0≤node (order n) i/2 ∧ node (order n) i/2≤t ↔ _
      constructor
      · rintro ⟨_,h⟩; linarith
      · intro h; exact ⟨by positivity,by linarith⟩
    rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ measurableSet_Icc]
    by_cases hh : node (order n) i≤2*t
    · rw [ite_eq_left hh,Set.indicator_of_mem (he.mpr hh),Pi.one_apply,mul_one,
        ENNReal.toReal_ofReal (by positivity [ (fejer_bounds n i).1])]
    · rw [ite_eq_right hh,Set.indicator_of_notMem (fun h=>hh (he.mp h)),mul_zero,ENNReal.toReal_zero,zero_div]
  · intro i _
    rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ measurableSet_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [Set.indicator_apply]; split <;> simp)

theorem angle_interior (n i : ℕ) (hi : i<order n) : angle (order n) i∈Ico 0 π := by
  constructor
  · unfold angle; positivity
  · have hp : (0:ℝ)<order n := by exact_mod_cast order_pos n
    apply (div_lt_iff₀ hp).mpr
    exact (mul_lt_mul_of_pos_right (by exact_mod_cast hi) pi_pos).trans_eq (mul_comm _ _)
theorem exact_bound (n : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) (1/2)) :
    |massMismatch (ν n) t|≤((order n:ℝ)*stepErr n+π/(2*(order n:ℝ)))/2 := by
  unfold massMismatch
  rw [cdf_eq,show cdf n (2*t)/2-t=(cdf n (2*t)-2*t)/2 from by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (unscaled n (fun i _ hi=>identity _ (angle_interior n i hi)) (2*t)
    ⟨by linarith [ht.1],by linarith [ht.2]⟩) (by norm_num)
theorem bound (n : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) (1/2)) :
    |massMismatch (ν n) t|≤5/(order n:ℝ) := by
  let p := (order n:ℝ)
  have hp : 2≤p := by dsimp [p]; exact_mod_cast order_ge_two n
  have hp0 : 0<p := by linarith
  have hD : 0<p-1 := by linarith
  have hπ := arctan_lt_self (show (0:ℝ)<1 by norm_num)
  rw [arctan_one] at hπ
  have H : π≤4 := by linarith
  have H2 : π^2≤16 := by nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr H)]
  refine (exact_bound n t ht).trans ?_
  change (p*(2/(p*(p-1))+π^2/(4*p^2))+π/(2*p))/2≤5/p
  have he : (p*(2/(p*(p-1))+π^2/(4*p^2))+π/(2*p))/2 =
      (2*p/(p-1)+π^2/4+π/2)/(2*p) := by field_simp [hp0.ne',hD.ne']
  rw [he]
  have he' : 2*p/(p-1)≤4 := (div_le_iff₀ hD).mpr (by linarith)
  apply (div_le_iff₀ (by positivity : 0<2*p)).mpr
  rw [show 5/p*(2*p)=10 from by field_simp [hp0.ne']; ring]
  linarith
theorem signed_coefficient {n : ℕ} (hn : 0<n) {s t : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (ht : t∈Icc (0:ℝ) (1/2)) :
    |s*massMismatch (ν n) t|≤((Real.sqrt (order n:ℝ))⁻¹)/4 := by
  let p := (order n:ℝ)
  have hp : 4≤p := by
    rw [show p=2*((n:ℝ)+1) from cast_order n]
    have hn' : (1:ℝ)≤n := by exact_mod_cast hn
    linarith
  have hp0 : 0<p := by linarith
  have hq : 0<Real.sqrt p := Real.sqrt_pos.mpr hp0
  have q2 := Real.sq_sqrt hp0.le
  have hlo : 2≤Real.sqrt p := by
    by_contra! h'; nlinarith
  rw [abs_mul,abs_of_nonneg hs.1]
  refine (mul_le_mul hs.2 (bound n t ht) (abs_nonneg _) (by norm_num : (0:ℝ)≤1/16)).trans ?_
  change (1/16:ℝ)*(5/p)≤(Real.sqrt p)⁻¹/4
  rw [← q2]
  rw [Real.sqrt_sq hq.le]
  field_simp [hq.ne']
  nlinarith
end
end ColdStartV13.VisitActualFejerDiscrepancy
#print axioms ColdStartV13.VisitActualFejerDiscrepancy.bound
#print axioms ColdStartV13.VisitActualFejerDiscrepancy.signed_coefficient
