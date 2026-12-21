import ColdStartV13.VisitFejerWeightError
import Mathlib.Data.Nat.Find
namespace ColdStartV13.VisitFejerCumulative
open Set MeasureTheory Finset Real
open ColdStartV13.Quadrature ColdStartV13.VisitFejerSpacing ColdStartV13.VisitFejerWeightError
noncomputable section
set_option maxHeartbeats 850000
def cdf (n : ℕ) (t : ℝ) := ∑ i∈range (order n+1),if node (order n) i≤t then fejer n i else 0
def stepErr (n : ℕ) :=
  2/((order n:ℝ)*((order n:ℝ)-1))+π^2/(4*(order n:ℝ)^2)
theorem prefix_bound (n : ℕ) (h : ∀ i, 0 < i → i < order n →
    π/2*sin (angle (order n) i)=1-fourierSum (angle (order n) i)) :
    ∀ (i : ℕ), i ≤ order n → |(∑ j∈range (i+1),fejer n j)-node (order n) i| ≤ (i:ℝ)*stepErr n := by
  intro i hi
  induction i with
  | zero => simp [node0,(fejer_endpoint_zero n).1]
  | succ i ih =>
    have hP : (0:ℝ)<order n := by exact_mod_cast order_pos n
    have hD : (0:ℝ)<(order n:ℝ)-1 := by rw [cast_order]; nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    have hStep : |fejer n (i+1)-(node (order n) (i+1)-node (order n) i)|≤stepErr n := by
      let u := (π/(2*(order n:ℝ)))*sin (angle (order n) (i+1))
      have hQ := sampled_spacing (order_pos n) i
      have hR : |fejer n (i+1)-u|≤2/((order n:ℝ)*((order n:ℝ)-1)) := by
        rcases lt_or_eq_of_le hi with hh|hh
        · exact weight_error n (i+1) (by omega) hh (h _ (by omega) hh)
        · rw [hh,(fejer_endpoint_zero n).2]
          have he : angle (order n) (order n)=π := by unfold angle; field_simp [hP.ne']
          dsimp [u]; rw [hh,he,sin_pi,mul_zero,sub_zero,abs_zero]; positivity
      calc
        _ = |(fejer n (i+1)-u) - (node (order n) (i+1)-node (order n) i-u)| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (add_le_add hR hQ)
    rw [sum_range_succ]
    have he : (∑ j∈range (i+1),fejer n j)+fejer n (i+1)-node (order n) (i+1) =
      ((∑ j∈range (i+1),fejer n j)-node (order n) i)+(fejer n (i+1)-(node (order n) (i+1)-node (order n) i)) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ((add_le_add (ih (by omega)) hStep).trans_eq ?_)
    push_cast; ring
theorem unscaled (n : ℕ) (h : ∀ i, 0 < i → i < order n →
    π/2*sin (angle (order n) i)=1-fourierSum (angle (order n) i)) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    |cdf n t-t|≤(order n:ℝ)*stepErr n+π/(2*(order n:ℝ)) := by
  let p := order n
  let u := node p
  classical
  let m := Nat.findGreatest (fun i=>u i≤t) p
  have hm : m≤p := Nat.findGreatest_le p
  have h0 : u 0≤t := by change node p 0≤t; rw [node0]; exact ht.1
  have hmt : u m≤t := Nat.findGreatest_spec (P:=fun i=>u i≤t) (Nat.zero_le p) h0
  have he (i : ℕ) (hi : i∈range (p+1)) : u i≤t ↔ i≤m := by
    constructor
    · intro hh; exact Nat.le_findGreatest (P:=fun i=>u i≤t) (by have bound := mem_range.mp hi; omega) hh
    · intro hh; exact (ordered (order_pos n) hh hm).trans hmt
  have hpref : cdf n t=∑ i∈range (m+1),fejer n i := by
    unfold cdf
    rw [show (∑ i∈range (p+1),if u i≤t then fejer n i else 0)=
      ∑ i∈range (p+1),if i≤m then fejer n i else 0 from sum_congr rfl (fun i hi=>if_congr (he i hi) rfl rfl)]
    rw [← sum_filter]
    congr 1; ext i
    simp only [mem_filter,Finset.mem_range]
    omega
  have hGap : |u m-t|≤π/(2*(p:ℝ)) := by
    by_cases hmp : m=p
    · have hU : u m=1 := by rw [hmp]; exact node_last (order_pos n)
      rw [hU,show t=1 from le_antisymm ht.2 (hU ▸ hmt),sub_self,abs_zero]
      have : (0:ℝ)<p := by exact_mod_cast order_pos n
      positivity
    · have hnext : t≤u (m+1) := by
        by_contra! hh
        have H := Nat.le_findGreatest (P:=fun i=>u i≤t) (by omega : m+1≤p) hh.le
        change m+1≤m at H
        omega
      rw [abs_of_nonpos (sub_nonpos.mpr hmt),neg_sub]
      exact (sub_le_sub_right hnext _).trans ((le_abs_self _).trans (gap (order_pos n) m))
  have herr : 0≤stepErr n := by
    have hp' : (0:ℝ)<order n := by exact_mod_cast order_pos n
    have hp'' : (0:ℝ)<(order n:ℝ)-1 := by rw [cast_order]; nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    unfold stepErr
    exact add_nonneg (div_nonneg (by norm_num) (mul_nonneg hp'.le hp''.le)) (by positivity)
  rw [hpref,show (∑ i∈range (m+1),fejer n i)-t=((∑ i∈range (m+1),fejer n i)-u m)+(u m-t) from by ring]
  exact (abs_add_le _ _).trans (add_le_add ((prefix_bound n h m hm).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) herr)) hGap)
end
end ColdStartV13.VisitFejerCumulative
#print axioms ColdStartV13.VisitFejerCumulative.unscaled
