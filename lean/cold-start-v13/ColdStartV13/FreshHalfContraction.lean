import ColdStartV13.VisitAuxiliaryContraction
import ColdStartV13.FreshReadoutLoss

/-! The source row contraction has room to spare: the existing signed
cube bound pays a factor 1/2 even for an auxiliary/controller visit.
This closes the scalar contraction premise in the fresh certificates. -/
namespace ColdStartV13.FreshHalfContraction
open ColdStartV13.Precision ColdStartV13.VisitScales ColdStartV13.VisitGrid
open ColdStartV13.VisitAuxiliaryContraction ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitValidity ColdStartV13.VisitCoefficients ColdStartV13.FreshReadoutLoss
noncomputable section

theorem auxiliary_contraction_half {A K s : ℕ} (hA : 90≤A) (hK : 16≤K)
    (hdy : K=2^s) (hcut : A^2≤K) :
    a A K * auxRowBound (s*A) (q A K) ≤ 1/2 := by
  let p := s*A
  let Q := q A K
  obtain ⟨_,hq,hq1,_,_,_,_⟩ := scheduled_row_inputs hA hK hdy hcut
  have hCard : (Fintype.card (Cube p):ℝ) ≤ 8*(Precision.n A K:ℝ) := by
    have h := card_cube_le p
    have hh : (2^p:ℕ)^4 = Precision.n A K := by unfold Precision.n p; rw [M₀_dyadic hdy]
    rw [hh] at h
    exact_mod_cast h
  have hnq : (Precision.n A K:ℝ) ≤ Q⁻¹ := by
    change (Precision.n A K:ℝ) ≤ (((Precision.n A K : ℝ)^K)⁻¹)⁻¹
    rw [inv_inv]
    have hn : 0 < Precision.n A K := by unfold Precision.n M₀; positivity
    have hh : (1:ℝ) ≤ Precision.n A K := by exact_mod_cast (show 1≤Precision.n A K by omega)
    simpa only [pow_one] using pow_le_pow_right₀ hh (show 1 ≤ K by omega)
  calc
    _ ≤ Q^A*((8*Q⁻¹)*(112/Q^20)) := by
      change Q^A * ((Fintype.card (Cube p):ℝ)*(112/Q^20)) ≤ _
      gcongr
      exact hCard.trans (mul_le_mul_of_nonneg_left hnq (by norm_num))
    _ = 896*Q^(A-21) := by
      nth_rewrite 1 [show A = A-21+21 by omega]
      rw [pow_add]
      field_simp [show Q≠0 from hq.ne']
      ring
    _ ≤ 896*(1/2:ℝ)^11 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (pow_le_pow_of_le_one hq.le (by linarith) (show 11≤A-21 by omega)).trans
        (pow_le_pow_left₀ hq.le hq1 _)
    _ ≤ 1/2 := by norm_num


theorem physical_row_contraction_half {A K s : ℕ} (hA : 90≤A) (hK : 16≤K)
    (hdy : K=2^s) (hcut : A^2≤K) :
    a A K * rowBound (s*A) (q A K) ≤ 1/2 := by
  obtain ⟨_,hq,hqh,_,_,_,_⟩ := scheduled_row_inputs hA hK hdy hcut
  have hq1 : q A K≤1 := hqh.trans (by norm_num)
  refine (mul_le_mul_of_nonneg_left ?_ (a_pos (by omega)).le).trans
    (auxiliary_contraction_half hA hK hdy hcut)
  unfold rowBound auxRowBound
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_of_le_one hq.le hq1 (by decide))

/-- A retained source row itself supplies the precision, grade and
readout-loss constants, including rows off the physical tree. -/
theorem actual_geometry_precision {A K s k : ℕ} {z : Row} 
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (row : Actual A K s k z) (hdepth : k<K/2) :
    let q := Precision.q A K
    let e := ε₀ A K
    let L : ℝ := bits A K s
    let R := z.ρ q
    (↑(2^(s*A):ℕ):ℝ)*alpha (s*A) R≤L ∧
    0<R^2/L ∧ R^2/L≤1 ∧ z.r⁻¹≤(e^4)⁻¹ ∧
    (R^2/L)⁻¹≤(e^2)⁻¹ ∧ z.δ≤(e^8)⁻¹ ∧ z.δ/(R^2/L)≤(e^10)⁻¹ := by
  intro q e L R
  let P := fixed_parameters hA hK hdy hcut
  obtain ⟨hr,_,_,ht,hR,hR1⟩ := (row.made P (by omega) hdepth).sizes P hdepth
  have hq0 : 0<q := P.q_range.1
  have hq1 : q≤1 := P.q_range.2.trans (by norm_num)
  have hbits : 0<bits A K s := by
    have hh := (bits_lower hK hdy (show 1≤A by omega)).1
    nlinarith only [hh,hK]
  have hL1 : 2≤L := (scheduled_row_inputs hA hK hdy hcut).2.2.2.1
  have hR0 : 0<R := (pow_pos hq0 _).trans_le hR
  have hψ : 0<R^2/L := div_pos (sq_pos_of_pos hR0) (by linarith)
  have hψ1 : R^2/L≤1 := (div_le_one (by linarith : 0<L)).2 (by nlinarith only [hR0,hR1,hL1])
  have hAmp := source_amplification hq0 hq1 hK (four_dvd hK hdy)
    (show e=q^(K/4) from rfl) hbits (ε₀_dyadic hK hdy) hr ht hR
  exact ⟨(scheduled_precision P (by omega) hR hR1).1,hψ,hψ1,hAmp⟩

end
end ColdStartV13.FreshHalfContraction

#print axioms ColdStartV13.FreshHalfContraction.auxiliary_contraction_half
#print axioms ColdStartV13.FreshHalfContraction.physical_row_contraction_half
#print axioms ColdStartV13.FreshHalfContraction.actual_geometry_precision
