import ColdStartV13.RoundingShallowCut
import ColdStartV13.RoundingMidpoints
import ColdStartV13.EulerReferenceCorrection

/-!
# Deterministic zero-noise rounding controller

A public list of 2d points is queried at each stage. The first high
midpoint score determines the shallow update; otherwise the current
ellipsoid is returned. The all-history query count and exact-oracle
success apply to this same finite recursion.
-/

namespace ColdStartV13.RoundingController

open Set InnerProductSpace Metric MeasureTheory
open ColdStartV13.ProxEllipsoid ColdStartV13.RoundingShallowCut ColdStartV13.RoundingMidpoints
open scoped RealInnerProductSpace BigOperators NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]

def requestOrder (d : ℕ) : List (Fin d × Bool) :=
  (List.finRange d).flatMap (fun i => [(i,false),(i,true)])

theorem requestOrder_mem (d : ℕ) (i : Fin d) (s : Bool) : (i,s) ∈ requestOrder d := by
  rw [requestOrder,List.mem_flatMap]
  exact ⟨i,by simp,by cases s <;> simp⟩

theorem requestOrder_length (d : ℕ) : (requestOrder d).length = 2*d := by
  have h (l : List (Fin d)) : (l.flatMap (fun i => [(i,false),(i,true)])).length = 2*l.length := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih]; omega
  rw [requestOrder,h,List.length_finRange]

def queryBatch (g : E → E) (S : Ellipsoid E) :
    List ((Fin (Module.finrank ℝ E) × Bool) × E) :=
  (requestOrder (Module.finrank ℝ E)).map (fun i => (i,g (midpoint S i.1 i.2)))

def firstHigh (S : Ellipsoid E) (replies : List ((Fin (Module.finrank ℝ E) × Bool) × E)) :
    Option ((Fin (Module.finrank ℝ E) × Bool) × E) :=
  replies.find? (fun a => decide (4 < inner ℝ a.2 (midpoint S a.1.1 a.1.2)))

/-- The exposed natural count charges every gradient query in the full
batch, including the final stopping round. -/
def search (g : E → E) : ℕ → Ellipsoid E → ℕ × Option (Ellipsoid E)
  | 0,_ => (0,none)
  | n+1,S =>
    let batch := queryBatch g S
    match firstHigh S batch with
    | none => (batch.length,some S)
    | some reply =>
      let p := search g n (shallowStep S reply.2)
      (batch.length+p.1,p.2)

theorem search_cost (g : E → E) (n : ℕ) (S : Ellipsoid E) :
    (search g n S).1 ≤ 2*(Module.finrank ℝ E)*n := by
  induction n generalizing S with
  | zero => simp [search]
  | succ n ih =>
    cases he : firstHigh S (queryBatch g S) with
    | none =>
      simp only [search,he]
      simp only [queryBatch,List.length_map,requestOrder_length]
      exact (by simpa only [mul_one] using Nat.mul_le_mul_left (2*Module.finrank ℝ E) (show 1 ≤ n+1 by omega))
    | some a =>
      simp only [search,he]
      simp only [queryBatch,List.length_map,requestOrder_length]
      have h := ih (shallowStep S a.2)
      calc
        _ ≤ 2*Module.finrank ℝ E+2*Module.finrank ℝ E*n := Nat.add_le_add_left h _
        _ = _ := by ring

theorem firstHigh_sound {F : E → ℝ} (hF : ConvexOn ℝ univ F) (hD : Differentiable ℝ F)
    (hn : ∀ x, 0 ≤ F x) (hd : 1 ≤ Module.finrank ℝ E)
    {S : Ellipsoid E} {a : (Fin (Module.finrank ℝ E) × Bool) × E}
    (hS : 0 < S.det) (hK : sublevel F ⊆ S.region)
    (ha : firstHigh S (queryBatch (gradient F) S) = some a) :
    0 < (shallowStep S a.2).det ∧ sublevel F ⊆ (shallowStep S a.2).region ∧
      (shallowStep S a.2).det ≤ S.det*Real.exp (-(1/(8*(Module.finrank ℝ E : ℝ)))) := by
  unfold firstHigh at ha
  have hScore : 4 < inner ℝ a.2 (midpoint S a.1.1 a.1.2) := by
    have hb := List.find?_some ha
    exact of_decide_eq_true hb
  obtain ⟨i,_,he⟩ := List.mem_map.mp (List.mem_of_find?_eq_some ha)
  subst a
  change 4 < inner ℝ (gradient F (midpoint S i.1 i.2)) (midpoint S i.1 i.2) at hScore
  obtain ⟨hg,hHalf⟩ := midpoint_cut_certificate hF hD hn S i.1 i.2 hScore
  obtain ⟨hpos,hdec⟩ := shallow_step_det hS hg hd
  refine ⟨hpos,fun x hx => shallow_step_contains hS.ne' hg hd (hK hx) ?_,hdec⟩
  have h := hHalf x hx
  exact h.trans (mul_le_mul_of_nonneg_right
    (by unfold vertexScale offset
        have hd0 : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd)
        exact one_div_le_one_div_of_le (by positivity) (by linarith)) (norm_nonneg _))

omit [CompleteSpace E] in
theorem firstHigh_none {g : E → E} {S : Ellipsoid E}
    (h : firstHigh S (queryBatch g S) = none) :
    ∀ i b, inner ℝ (g (midpoint S i b)) (midpoint S i b) ≤ 4 := by
  unfold firstHigh at h
  intro i b
  let a := ((i,b),g (midpoint S i b))
  have ha : a ∈ queryBatch g S := List.mem_map.mpr ⟨(i,b),requestOrder_mem _ _ _,rfl⟩
  have hs := (List.find?_eq_none.mp h) a ha
  simpa only [a,decide_eq_true_eq,not_lt] using hs

theorem search_success {F : E → ℝ} (hF : ConvexOn ℝ univ F)
    (hD : Differentiable ℝ F) (h0 : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hd : 1 ≤ Module.finrank ℝ E) (n : ℕ) (S S' : Ellipsoid E)
    (hS : 0 < S.det) (hK : sublevel F ⊆ S.region)
    (hOut : (search (gradient F) n S).2 = some S') :
    0 < S'.det ∧ sublevel F ⊆ S'.region ∧
      ∀ x, ‖x‖ ≤ 1 → F (innerCenter S'+innerFactor S' x) ≤ 1 := by
  induction n generalizing S with
  | zero => simp [search] at hOut
  | succ n ih =>
    cases h : firstHigh S (queryBatch (gradient F) S) with
    | none =>
      simp only [search,h,Option.some.injEq] at hOut
      subst S'
      exact ⟨hS,hK,midpoint_inner_certificate hF hD h0 hd S (firstHigh_none h)⟩
    | some a =>
      obtain ⟨hp,hks,_⟩ := firstHigh_sound hF hD hn hd hS hK h
      exact ih _ hp hks (by simpa only [search,h] using hOut)

section Volume

variable [MeasurableSpace E] [BorelSpace E]

/-- Every full-budget failure would force the positive determinant to
be smaller than the determinant of a ball the controller preserves. -/
theorem search_failure_det {F : E → ℝ} (hF : ConvexOn ℝ univ F)
    (hD : Differentiable ℝ F) (hn : ∀ x, 0 ≤ F x)
    (hd : 1 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r)
    (hBall : closedBall (0:E) r ⊆ sublevel F)
    (n : ℕ) (S : Ellipsoid E) (hS : 0 < S.det) (hK : sublevel F ⊆ S.region)
    (hFail : (search (gradient F) n S).2 = none) :
    r^Module.finrank ℝ E ≤ S.det*(Real.exp (-(1/(8*(Module.finrank ℝ E : ℝ)))))^n := by
  induction n generalizing S with
  | zero =>
    simpa only [pow_zero,mul_one] using Ellipsoid.det_lower_of_contains S hr (0:E) (hBall.trans hK) hS.le
  | succ n ih =>
    cases h : firstHigh S (queryBatch (gradient F) S) with
    | none => simp [search,h] at hFail
    | some a =>
      obtain ⟨hp,hks,hdec⟩ := firstHigh_sound hF hD hn hd hS hK h
      have hh := ih _ hp hks (by simpa only [search,h] using hFail)
      refine hh.trans ?_
      rw [pow_succ]
      have he := mul_le_mul_of_nonneg_right hdec (by positivity :
        0 ≤ (Real.exp (-(1/(8*(Module.finrank ℝ E : ℝ)))))^n)
      exact he.trans_eq (by ring)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Initial known-mode localization: no potential calls are made.
The radius is the conservative 1/(4√κ) from the cited controller. -/
theorem initial_ball_certificates {F : E → ℝ} (hF : StrongConvexOn univ 1 F)
    (hD : Differentiable ℝ F) (h0 : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    {κ : ℝ≥0} (hκ : 1 ≤ κ) (hG : LipschitzWith κ (gradient F)) :
    closedBall (0:E) (1/(4*Real.sqrt κ)) ⊆ sublevel F ∧
      sublevel F ⊆ closedBall (0:E) (Real.sqrt 2) := by
  have hzero : gradient F 0 = 0 := gradient_at_mode_zero 0 (fun x => h0.symm ▸ hn x)
  have hκ0 : 0 < (κ:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hκ)
  constructor
  · intro x hx
    rw [mem_closedBall,dist_zero_right] at hx
    let C := closedBall (0:E) ‖x‖
    have hb (z : E) (hz : z ∈ C) : ‖fderiv ℝ F z‖ ≤ (κ:ℝ)*‖x‖ := by
      rw [← toDual_gradient,(toDual ℝ E).norm_map]
      have hh := hG.dist_le_mul z 0
      rw [hzero,dist_zero_right,dist_zero_right] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (by simpa only [C,mem_closedBall,dist_zero_right] using hz) hκ0.le)
    have ht := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hD z) hb
      (convex_closedBall 0 ‖x‖) (mem_closedBall_self (norm_nonneg _))
      (by simp [C] : x ∈ C)
    rw [h0,sub_zero,Real.norm_of_nonneg (hn x)] at ht
    have hh := pow_le_pow_left₀ (norm_nonneg _) hx 2
    have hk : (κ:ℝ)*(1/(4*Real.sqrt κ))^2 = 1/16 := by
      rw [div_pow,mul_pow,Real.sq_sqrt hκ0.le]
      field_simp
      norm_num
    change F x ≤ 1
    calc
      _ ≤ (κ:ℝ)*‖x‖^2 := ht.trans_eq (by rw [sub_zero]; ring)
      _ ≤ (κ:ℝ)*(1/(4*Real.sqrt κ))^2 := mul_le_mul_of_nonneg_left hh hκ0.le
      _ ≤ 1 := by rw [hk]; norm_num
  · intro x hx
    have hh := strong_tangent hF hD (0:E) x
    rw [h0,zero_add,sub_zero,← toDual_gradient,hzero,map_zero,
      zero_apply,zero_add] at hh
    have hx' : F x ≤ 1 := hx
    rw [mem_closedBall,dist_zero_right,Real.le_sqrt (norm_nonneg _) (by norm_num)]
    linarith only [hh,hx']

/-- An explicit number of rounds of order d² log(2κ). -/
def roundLimit (d : ℕ) (κ : ℝ) : ℕ :=
  2+⌈8*(d:ℝ)^2*Real.log (8*Real.sqrt κ)⌉₊

/-- The finite deterministic controller returns on the exact gradient
oracle, and preserves both true source geometric relations. -/
theorem normalized_rounding {F : E → ℝ} (hF : StrongConvexOn univ 1 F)
    (hD : Differentiable ℝ F) (h0 : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    {κ : ℝ≥0} (hκ : 1 ≤ κ) (hG : LipschitzWith κ (gradient F))
    (hd : 1 ≤ Module.finrank ℝ E) :
    let n := roundLimit (Module.finrank ℝ E) κ
    let out := search (gradient F) n (Ellipsoid.start 2)
    out.1 ≤ 2*(Module.finrank ℝ E)*n ∧
    ∃ S : Ellipsoid E, out.2 = some S ∧ 0 < S.det ∧ sublevel F ⊆ S.region ∧
      ∀ x, ‖x‖ ≤ 1 → F (innerCenter S+innerFactor S x) ≤ 1 := by
  intro n out
  let d : ℝ := Module.finrank ℝ E
  let r : ℝ := 1/(4*Real.sqrt κ)
  let S : Ellipsoid E := Ellipsoid.start 2
  have hd0 : 0 < d := by unfold d; exact_mod_cast (zero_lt_one.trans_le hd)
  have hκ0 : 0 < (κ:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hκ)
  have hr : 0 < r := by unfold r; positivity
  have hS : 0 < S.det := by unfold S; rw [Ellipsoid.start_det]; positivity
  have ⟨hBall,hOuter⟩ := initial_ball_certificates hF hD h0 hn hκ hG
  have hK : sublevel F ⊆ S.region := by
    unfold S
    rw [Ellipsoid.start_region (by norm_num : (0:ℝ) < 2)]
    exact hOuter.trans (closedBall_subset_closedBall ((Real.sqrt_le_iff).2 (by norm_num)))
  have hCv := strongConvexOn_zero.mp (hF.mono (by norm_num))
  refine ⟨search_cost (gradient F) n S,?_⟩
  cases hOut : (search (gradient F) n S).2 with
  | some S' => exact ⟨S',rfl,search_success hCv hD h0 hn hd n S S' hS hK hOut⟩
  | none =>
    exfalso
    have hfail := search_failure_det hCv hD hn hd hr hBall n S hS hK hOut
    unfold S at hfail
    rw [Ellipsoid.start_det] at hfail
    have hh := Real.log_le_log (pow_pos hr _) hfail
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Real.log_exp] at hh
    change d*Real.log r ≤ d*Real.log 2+(n:ℝ)*(-(1/(8*d))) at hh
    have hN : 8*d^2*Real.log (8*Real.sqrt κ) < (n:ℝ) := by
      have h := Nat.le_ceil (8*d^2*Real.log (8*Real.sqrt κ))
      unfold n roundLimit
      change 8*d^2*Real.log (8*Real.sqrt κ) < ((2+⌈8*d^2*Real.log (8*Real.sqrt κ)⌉₊ : ℕ):ℝ)
      rw [Nat.cast_add,Nat.cast_ofNat]
      linarith only [h]
    have he : 2/r = 8*Real.sqrt κ := by unfold r; rw [div_div_eq_mul_div,div_one]; ring
    have hh' := (lt_div_iff₀ (show 0 < 8*d by positivity)).2 (show
      d*Real.log (8*Real.sqrt κ)*(8*d) < (n:ℝ) by
        convert hN using 1
        ring)
    rw [← he,Real.log_div (by norm_num) hr.ne'] at hh'
    rw [show -(1/(8*d)) = -(8*d)⁻¹ by simp] at hh
    rw [div_eq_inv_mul] at hh'
    nlinarith only [hh,hh']

end Volume
end
end ColdStartV13.RoundingController
