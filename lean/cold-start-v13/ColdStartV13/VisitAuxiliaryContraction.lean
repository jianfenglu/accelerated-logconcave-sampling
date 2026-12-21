import ColdStartV13.ComparisonTableBounds
import ColdStartV13.VisitAuxClock

/-! Exact contraction for every live auxiliary cube. Unlike the physical
row theorem, this covers actual `V`-scaled reference speeds and their
radius-dependent local grade. -/
namespace ColdStartV13.VisitAuxiliaryContraction

open ColdStartV13.Precision ColdStartV13.VisitScales ColdStartV13.VisitValidity
open ColdStartV13.VisitStorageBridge ColdStartV13.VisitCoefficients ColdStartV13.VisitAuxClock
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.ComparisonTableBounds
open scoped BigOperators

noncomputable section

def auxRowBound (p : ℕ) (q : ℝ) : ℝ := (Fintype.card (Cube p):ℝ)*(112/q^20)

theorem auxRowBound_nonneg (p : ℕ) (q : ℝ) : 0≤auxRowBound p q := by
  unfold auxRowBound
  positivity

theorem auxiliary_contraction_numeric {A K s : ℕ} (hA : 90≤A) (hK : 16≤K)
    (hdy : K=2^s) (hcut : A^2≤K) :
    a A K * auxRowBound (s*A) (q A K) < 1 := by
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
    _ ≤ 896*(1/2:ℝ)^10 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (pow_le_pow_of_le_one hq.le (by linarith) (show 10≤A-21 by omega)).trans
        (pow_le_pow_left₀ hq.le hq1 _)
    _ < 1 := by norm_num

/-- True geometry at every structurally reachable row; no stochastic
restriction on the input center or noise is imposed. -/
theorem live_geometry {A K s d n : ℕ} {cfg : Config (s*A) d} (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K) :
    let Q := q A K
    let L : ℝ := bits A K s
    let r := cfg.row.radius
    let δ := cfg.row.speed
    let R₀ := R Q (r*δ)
    0<r ∧ r≤1 ∧ 1/2≤δ ∧ r*δ≤cap Q ∧ 0<R₀ ∧ Q^2≤R₀ ∧ R₀≤1/2 ∧ 2≤L := by
  intro Q L r δ R₀
  let P := fixed_parameters hA hK hdy hcut
  have ht := live.ready P (by omega)
  obtain ⟨hq,hq1⟩ := P.q_range
  obtain ⟨hr,hr1,hδ,hc,_⟩ := ht.current.shape.bounds hq hq1
  have hδ' : 0<cfg.row.speed := by linarith
  have hR := one_step hq hq1 (mul_pos hr hδ') hc
  have hL := (scheduled_row_inputs hA hK hdy hcut).2.2.2.1
  exact ⟨hr,hr1,hδ,hc,R_pos hq _,hR.1,hR.2.1,hL⟩

theorem live_cube_width {A K s d n : ℕ} {cfg : Config (s*A) d} (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K) (i : Cube (s*A)) :
    0<cubeWidth (q A K) (bits A K s) cfg i ∧ cubeWidth (q A K) (bits A K s) cfg i≤1 := by
  obtain ⟨hr,hr1,_,_,hR,_,hR1,hL⟩ := live_geometry live hA hK hdy hcut
  have h := scale_bounds hR hR1 hL i
  exact ⟨mul_pos hr h.1,(mul_le_of_le_one_right hr.le h.2).trans hr1⟩

theorem live_cube_rows {A K s d n : ℕ} {cfg : Config (s*A) d} (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K) (i : Cube (s*A)) :
    ∑ j, |cubeMatrix (q A K) (bits A K s) cfg i j| ≤ auxRowBound (s*A) (q A K) := by
  obtain ⟨hr,hr1,hδ,hτ,hR,hRQ,hR1,hL⟩ := live_geometry live hA hK hdy hcut
  let Q := q A K
  let L : ℝ := bits A K s
  let τ := cfg.row.radius*cfg.row.speed
  let R₀ := R Q τ
  let P := fixed_parameters hA hK hdy hcut
  have hq : 0<Q := P.q_range.1
  obtain ⟨hα,hM⟩ := scheduled_precision P (by omega) hRQ hR1
  have hC := coefficient_bound hr.le hr1 hδ hR hR1 hL hα hM i
  have hTau : τ≤(Q^16)⁻¹ := hτ.trans (cap_le hq)
  have hD : Q^4≤R₀^2*L := by
    have hh := pow_le_pow_left₀ (sq_nonneg Q) hRQ 2
    rw [← pow_mul,show 2*2=4 by norm_num] at hh
    exact hh.trans (le_mul_of_one_le_right (sq_nonneg R₀) (by linarith))
  have hf : 112*τ/(R₀^2*L)≤112/Q^20 := by
    calc
      _ ≤ (112*(Q^16)⁻¹)/Q^4 := div_le_div_of_nonneg_right (by gcongr) (by positivity) |>.trans
        (by gcongr)
      _ = _ := by field_simp
  have hEach (j : Cube (s*A)) : |cubeMatrix Q L cfg i j|≤112/Q^20 :=
    (abs_coordinate_le_row _ _).trans (hC.trans hf)
  exact (Finset.sum_le_sum (fun j _=>hEach j)).trans_eq (by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,auxRowBound,Q])

end
end ColdStartV13.VisitAuxiliaryContraction
