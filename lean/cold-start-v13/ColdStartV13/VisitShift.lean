import ColdStartV13.VisitScales
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

/-!
# The §5 Gaussian shift is well-defined

The row bound uses the actual disjoint blocks of (extend), including the
individual column speeds assigned to the new grid. This isolates the two
analytic estimates required from §4: the initial row norm and the local
matrix row bound. No Gaussian independence or coupling is asserted here.
-/

namespace ColdStartV13.VisitShift

open Real VisitScales

noncomputable section

def endpoint (R : ℝ) := √(1-R^2)
def radial (t θ : ℝ) := √(1-t^2-θ^2)
def retained (R t : ℝ) := 1 - t / endpoint R

variable {R₀ L t θ q r δ β C : ℝ}

/-- The grid and output copies use the same geometry. The estimates
hold even for the coincident labels of the zero-gain row. -/
structure Geometry (R₀ L t θ : ℝ) : Prop where
  ratio_pos : 0 < R₀
  ratio_hi : R₀ ≤ 1/2
  precision : 2 ≤ L
  time_lo : 0 ≤ t
  time_hi : t ≤ endpoint R₀
  angle : |θ| ≤ R₀^2/L

theorem Geometry.endpoint_bounds (g : Geometry R₀ L t θ) :
    0 < endpoint R₀ ∧ endpoint R₀ ≤ 1 ∧ endpoint R₀ ^ 2 = 1-R₀^2 := by
  have h : 0 < 1-R₀^2 := by nlinarith [g.ratio_pos, g.ratio_hi]
  exact ⟨sqrt_pos_of_pos h, sqrt_le_one.mpr (by nlinarith), sq_sqrt h.le⟩

theorem Geometry.angle_sq (g : Geometry R₀ L t θ) : θ^2 ≤ R₀^2/L^2 := by
  have h : R₀^2 ≤ R₀ := by nlinarith [g.ratio_pos, g.ratio_hi]
  have hp : 0 < L := by linarith [g.precision]
  rw [← sq_abs, ← div_pow]
  exact pow_le_pow_left₀ (abs_nonneg θ)
    (g.angle.trans (div_le_div_of_nonneg_right h hp.le)) 2

theorem Geometry.radial_bounds (g : Geometry R₀ L t θ) :
    radial t θ ^ 2 = 1-t^2-θ^2 ∧ R₀/√2 ≤ radial t θ ∧
    R₀/2 ≤ radial t θ ∧ radial t θ ≤ 1 := by
  have ht := pow_le_pow_left₀ g.time_lo g.time_hi 2
  rw [g.endpoint_bounds.2.2] at ht
  have ha := g.angle_sq.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num : (0:ℝ)<2)
    (by nlinarith [g.precision]))
  have hh : R₀^2/2 ≤ 1-t^2-θ^2 := by linarith
  have hsq : radial t θ ^ 2 = 1-t^2-θ^2 :=
    sq_sqrt (le_trans (by positivity) hh)
  refine ⟨hsq, le_sqrt_of_sq_le ?_, le_sqrt_of_sq_le ?_, sqrt_le_one.mpr (by nlinarith)⟩
  · rw [div_pow, sq_sqrt (by norm_num)]
    exact hh
  · nlinarith

theorem Geometry.retained_bounds (g : Geometry R₀ L t θ) :
    0 ≤ retained R₀ t ∧ retained R₀ t / radial t θ ≤ 1 + 2/L^2 := by
  obtain ⟨hω, hω1, _⟩ := g.endpoint_bounds
  obtain ⟨hsq, _, hβ, _⟩ := g.radial_bounds
  have hβp : 0 < radial t θ := by linarith [g.ratio_pos]
  have hrt : retained R₀ t ≤ 1-t := by
    apply sub_le_sub_left
    exact (le_div_iff₀ hω).mpr (mul_le_of_le_one_right g.time_lo hω1)
  have hr0 : 0 ≤ retained R₀ t := sub_nonneg.mpr ((div_le_one hω).mpr g.time_hi)
  have hrt2 : retained R₀ t ^ 2 ≤ 1-t^2 := by
    apply le_trans (pow_le_pow_left₀ hr0 hrt 2)
    nlinarith [g.time_lo, g.time_hi.trans hω1]
  have hr2 : R₀^2 ≤ 2 * radial t θ^2 := by
    have hl := g.radial_bounds.2.1
    have hRp := g.ratio_pos
    have hm := pow_le_pow_left₀ (by positivity : 0 ≤ R₀ / √2) hl 2
    rw [div_pow, sq_sqrt (by norm_num)] at hm
    linarith
  have hθ : θ^2 ≤ (2/L^2) * radial t θ^2 := by
    rw [div_mul_eq_mul_div]
    exact g.angle_sq.trans (div_le_div_of_nonneg_right hr2 (sq_nonneg _))
  refine ⟨hr0, (div_le_iff₀ hβp).mpr ?_⟩
  apply (sq_le_sq₀ hr0 (by positivity)).mp
  have h1 : 1 + 2/L^2 ≤ (1+2/L^2)^2 := by
    nlinarith [show (0:ℝ) ≤ 2/L^2 by positivity]
  rw [mul_pow]
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))

variable {I J : Type*} [Fintype I] [Fintype J]

def normRow (a : I → ℝ) := √(∑ i, (a i)^2)
def D (r : ℝ) (w speed : I → ℝ) := normRow (fun i => w i / speed i) / r

def extend (α : ℝ) (w : I → ℝ) (a : J → ℝ) : I ⊕ J → ℝ :=
  Sum.elim (fun i => α * w i) a

def speeds (speed : I → ℝ) (q r δ : ℝ) (scale : J → ℝ) : I ⊕ J → ℝ :=
  Sum.elim speed (fun j => V q (r*δ) / (r * scale j))

theorem normRow_sq (a : I → ℝ) : normRow a ^ 2 = ∑ i, (a i)^2 :=
  sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem normRow_nn (a : I → ℝ) : 0 ≤ normRow a := sqrt_nonneg _

theorem D_nn (hr : 0 < r) (w speed : I → ℝ) : 0 ≤ D r w speed :=
  div_nonneg (normRow_nn _) hr.le

theorem new_column (hq : 0 < q) (hr : 0 < r) (hδ : 0 < δ)
    (hs : 0 < β) (hs1 : β ≤ 1) (a : ℝ) :
    (a / (V q (r*δ) / (r * β)))^2 ≤ ((2 * R q (r*δ))^3/δ)^2 * a^2 := by
  have hp := R_pos hq (r*δ)
  have he : a / (V q (r*δ) / (r * β)) = ((2 * R q (r*δ))^3 / δ) * a * β := by
    rw [V]
    field_simp
  rw [he, mul_pow, mul_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.le hs1)

/-- Disjointness gives a sum of squares, with no factor measuring the
number of tables or grid rows. -/
theorem block_norm (w speed : I → ℝ) (a scale : J → ℝ)
    (hq : 0 < q) (hr : 0 < r) (hδ : 0 < δ) (hs : ∀ j, 0 < scale j ∧ scale j ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) :
    normRow (fun i => extend α w a i / speeds speed q r δ scale i) ≤
      α * normRow (fun i => w i / speed i) + ((2 * R q (r*δ))^3/δ) * normRow a := by
  have hp := R_pos hq (r*δ)
  have hpos : 0 ≤ α * normRow (fun i => w i / speed i) := mul_nonneg hα (normRow_nn _)
  have hpos' : 0 ≤ ((2 * R q (r*δ))^3/δ) * normRow a :=
    mul_nonneg (by positivity) (normRow_nn _)
  have ho : (∑ i, (α * w i / speed i)^2) =
      (α * normRow (fun i => w i / speed i))^2 := by
    rw [mul_pow, normRow_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hn : (∑ j, (a j / (V q (r*δ) / (r * scale j)))^2) ≤
      (((2 * R q (r*δ))^3/δ) * normRow a)^2 := by
    rw [mul_pow, normRow_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => new_column hq hr hδ (hs j).1 (hs j).2 (a j)
  apply (sq_le_sq₀ (normRow_nn _) (add_nonneg hpos hpos')).mp
  rw [normRow_sq, Fintype.sum_sum_type]
  simp only [extend, speeds, Sum.elim_inl, Sum.elim_inr]
  rw [ho]
  nlinarith [mul_nonneg hpos hpos']

/-- A single (extend) with the §4 local-size estimate. -/
theorem D_step (w speed : I → ℝ) (a scale : J → ℝ)
    (hq : 0 < q) (hr : 0 < r) (hδ : 0 < δ) (hs : ∀ j, 0 < scale j ∧ scale j ≤ 1)
    (g : Geometry (R q (r*δ)) L t θ) (hc : 0 ≤ C)
    (hA : normRow a ≤ C * (r*δ) / (R q (r*δ)^2 * L)) :
    D (r * radial t θ) (extend (retained (R q (r*δ)) t) w a) (speeds speed q r δ scale) ≤
      (1 + 2/L^2) * D r w speed + 16*C/L := by
  let p := R q (r*δ)
  let α := retained p t
  let b := radial t θ
  have hp : 0 < p := g.ratio_pos
  have hl : 0 < L := by linarith [g.precision]
  have hb : p/2 ≤ b := g.radial_bounds.2.2.1
  have hbp : 0 < b := by linarith
  have hblock := block_norm w speed a scale hq hr hδ hs g.retained_bounds.1
  have hlocal : ((2*p)^3/δ) * normRow a / (r*b) ≤ 16*C/L := by
    calc
      _ ≤ ((2*p)^3/δ) * (C * (r*δ) / (p^2 * L)) / (r*b) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by positivity)) (by positivity)
      _ = (8*p/b) * C/L := by field_simp; ring
      _ ≤ _ := by
        have he : 8*p/b ≤ 16 := (div_le_iff₀ hbp).mpr (by linarith)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he hc) hl.le
  calc
    _ ≤ (α * normRow (fun i => w i / speed i) + ((2*p)^3/δ) * normRow a) / (r*b) :=
      div_le_div_of_nonneg_right hblock (by positivity)
    _ = α/b * D r w speed + ((2*p)^3/δ) * normRow a / (r*b) := by
      unfold D
      rw [add_div]
      ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_right g.retained_bounds.2 (D_nn hr w speed)) hlocal

/-- Store the D estimate with the row, not the identity of the most
recent caller. This is stable under references to any old row. -/
structure Ready (q L C : ℝ) (h : ℕ) (r δ : ℝ) (w speed : I → ℝ) : Prop where
  scope : InScope q h r δ
  bound : D r w speed ≤ (1 + 17 * (h:ℝ)) * C / L

variable {h : ℕ} {w speed : I → ℝ}

theorem root_D (w : I → ℝ) :
    normRow (fun i => w i / (1/2)) = 2 * normRow w := by
  apply (sq_eq_sq₀ (normRow_nn _) (mul_nonneg (by norm_num) (normRow_nn _))).mp
  rw [normRow_sq, mul_pow, normRow_sq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Ready.initial (w : I → ℝ) (q : ℝ) (hr : 1/2 ≤ r) (hr1 : r ≤ 1)
    (hl : 0 < L) (hc : 0 ≤ C) (hw : normRow w ≤ C/(4*L)) :
    Ready q L C 0 r (1/2) w (fun _ => 1/2) := by
  refine ⟨.initial hr hr1, ?_⟩
  rw [D, root_D]
  simp only [Nat.cast_zero, mul_zero, add_zero, one_mul]
  calc
    _ ≤ 2 * (C/(4*L)) / (1/2) :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) hr
    _ = C/L := by ring

theorem Ready.older (z : Ready q L C h r δ w speed) (hc : 0 ≤ C) (hl : 0 < L) :
    Ready q L C (h+1) r δ w speed := by
  refine ⟨.older z.scope, z.bound.trans ?_⟩
  apply div_le_div_of_nonneg_right _ hl.le
  apply mul_le_mul_of_nonneg_right _ hc
  push_cast
  linarith

private theorem propagate (hc : 0 ≤ C) (hl : 8*((h:ℝ)+1) ≤ L) :
    (1+2/L^2)*((1 + 17*(h:ℝ))*C/L) + 16*C/L ≤
      (1+17*((h+1:ℕ):ℝ))*C/L := by
  have hn : 0 ≤ (h:ℝ) := by positivity
  have hlp : 0 < L := by linarith
  have hnum : 2*(1 + 17*(h:ℝ)) ≤ L^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hl 2]
  have hmul := mul_le_mul_of_nonneg_right hnum hc
  push_cast
  field_simp
  nlinarith only [hmul]

theorem Ready.grid (z : Ready q L C h r δ w speed) (hq : 0 < q) (hq2 : q ≤ 1/2)
    (a scale : J → ℝ) (hs : ∀ j, 0 < scale j ∧ scale j ≤ 1)
    (g : Geometry (R q (r*δ)) L t θ) (hc : 0 ≤ C) (hl : 8*((h:ℝ)+1) ≤ L)
    (hA : normRow a ≤ C * (r*δ) / (R q (r*δ)^2 * L)) :
    Ready q L C (h+1) (r * radial t θ) (V q (r*δ) / (r * radial t θ))
      (extend (retained (R q (r*δ)) t) w a) (speeds speed q r δ scale) := by
  obtain ⟨hr, _, hd, _, _⟩ := z.scope.bounds hq hq2
  refine ⟨.grid z.scope g.radial_bounds.2.2.1 g.radial_bounds.2.2.2, ?_⟩
  have hD := D_step w speed a scale hq hr (by linarith : 0 < δ) hs g hc hA
  exact hD.trans ((add_le_add (mul_le_mul_of_nonneg_left z.bound (by positivity)) le_rfl).trans
    (propagate hc hl))

theorem Ready.output (z : Ready q L C h r δ w speed) (hq : 0 < q) (hq2 : q ≤ 1/2)
    (a scale : J → ℝ) (hs : ∀ j, 0 < scale j ∧ scale j ≤ 1)
    (hc : 0 ≤ C) (hl : 8*((h:ℝ)+1) ≤ L)
    (hA : normRow a ≤ C * (r*δ) / (R q (r*δ)^2 * L)) :
    Ready q L C (h+1) (r * R q (r*δ)) δ
      (extend 0 w a) (speeds speed q r δ scale) := by
  obtain ⟨hr, _, hd, hcap, _⟩ := z.scope.bounds hq hq2
  have hp := R_pos hq (r*δ)
  have hu := (one_step hq hq2 (by nlinarith : 0 < r*δ) hcap).2.1
  have hl2 : 2 ≤ L := by linarith [Nat.cast_nonneg (α:=ℝ) h]
  have hl0 : 0 < L := by linarith
  have g : Geometry (R q (r*δ)) L (endpoint (R q (r*δ))) 0 :=
    ⟨hp, hu, hl2, sqrt_nonneg _, le_rfl, by rw [abs_zero]; positivity⟩
  have ha : retained (R q (r*δ)) (endpoint (R q (r*δ))) = 0 := by
    rw [retained, div_self g.endpoint_bounds.1.ne', sub_self]
  have hb : radial (endpoint (R q (r*δ))) 0 = R q (r*δ) := by
    rw [radial, g.endpoint_bounds.2.2, sub_sub_cancel, zero_pow (by decide : 2 ≠ 0),
      sub_zero, sqrt_sq hp.le]
  have hh := (z.grid hq hq2 a scale hs g hc hl hA).bound
  rw [ha, hb] at hh
  exact ⟨.output z.scope, hh⟩

/-- The comparison variance recursion needs only the upper bound 2.
The shift's radicand is bounded away from zero, uniformly in the visit. -/
theorem Ready.shift {K σ₂ : ℝ} (z : Ready q L C h r δ w speed)
    (hq : 0 < q) (hq2 : q ≤ 1/2) (hc : 0 ≤ C)
    (hk : 1 ≤ K) (hkc : 72*C ≤ K) (hl : K^2 ≤ L) (hh : (h:ℝ) ≤ K) (hv : σ₂ ≤ 2) :
    D r w speed ≤ 1/4 ∧ 5/8 ≤ endpoint (R q (r*δ))^2 - σ₂ * D r w speed ^ 2 := by
  obtain ⟨hr, _, hd, hcap, _⟩ := z.scope.bounds hq hq2
  have hp := R_pos hq (r*δ)
  have hu := (one_step hq hq2 (by nlinarith : 0 < r*δ) hcap).2.1
  have hl0 : 0 < L := by nlinarith
  have huD : D r w speed ≤ 1/4 := by
    refine z.bound.trans ((div_le_iff₀ hl0).mpr ?_)
    have h1 := mul_le_mul_of_nonneg_right
      (show 1+17*(h:ℝ) ≤ 18*K by linarith) hc
    nlinarith [mul_le_mul_of_nonneg_left hkc (show 0 ≤ K by linarith)]
  have hqD := pow_le_pow_left₀ (D_nn hr w speed) huD 2
  refine ⟨huD, ?_⟩
  rw [endpoint, sq_sqrt (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg (D r w speed))]

end

end ColdStartV13.VisitShift
