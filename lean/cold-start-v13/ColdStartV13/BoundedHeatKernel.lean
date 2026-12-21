import ColdStartV13.StandardAxiomAudit
import ColdStartV13.BoundedBackwardHeat

/-! Analytic Gaussian-kernel derivatives with a jointly local, spatially
integrable widened-kernel envelope. These apply against any bounded
test, without assuming it vanishes at infinity. -/
namespace ColdStartV13.BoundedHeatKernel
open Set Filter Topology MeasureTheory InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.BoundedBackwardHeat
open scoped Laplacian
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

def K (t : ℝ) (y x : E) : ℝ := prefactor E t*weight t y x

theorem K_eq_density (t : ℝ) (y x : E) : K t y x = density (.dirac y) t x := by
  rw [density_dirac_heat]
  unfold K weight
  rw [norm_sub_rev x y]

def D (t : ℝ) (y x : E) : E →L[ℝ] ℝ :=
  (K t y x/t) • innerSL ℝ (x-y)

def I : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ

def DD (t : ℝ) (y x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (K t y x/t) • (-(I (E:=E))) + (t⁻¹ • D t y x).smulRight (innerSL ℝ (x-y))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel_hasFDerivAt {t : ℝ} (ht : 0 < t) (y x : E) :
    HasFDerivAt (fun z => K t z x) (D t y x) y := by
  have hL : HasFDerivAt (fun z : E => x-z) (-ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).const_sub x
  have hn := hL.norm_sq
  have hf := (((hn.neg.mul_const ((2*t)⁻¹)).exp).const_mul (prefactor E t))
  convert hf using 1
  · funext z; unfold K weight; rw [div_eq_mul_inv]; rfl
  · ext z
    simp only [D,K, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      inner_neg_right, Pi.neg_apply, weight]
    rw [div_eq_mul_inv (-‖x-y‖^2) (2*t)]
    field_simp
    ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel_derivative_hasFDerivAt {t : ℝ} (ht : 0 < t) (y x : E) :
    HasFDerivAt (fun z => D t z x) (DD t y x) y := by
  have hc := (kernel_hasFDerivAt ht y x).mul_const t⁻¹
  have hL : HasFDerivAt (fun z : E => x-z) (-ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).const_sub x
  have hv := (innerSL ℝ).hasFDerivAt.comp y hL
  have h := hc.smul hv
  have hf : ((fun z => K t z x * t⁻¹) • ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) ∘ fun z => x-z)) =
      (fun z => D t z x) := by
    funext z
    change (K t z x*t⁻¹) • innerSL ℝ (x-z) = _
    rw [D,div_eq_mul_inv]
  have hJ : ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp (-ContinuousLinearMap.id ℝ E)) =
      -(I (E:=E)) := by
    ext v z
    change inner ℝ (-v) z = -inner ℝ v z
    exact inner_neg_left _ _
  rw [hf,hJ,← div_eq_mul_inv] at h
  exact h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel_shift_weight_bound {b : ℝ} (hb : 0 < b) {y y₀ x : E}
    (hy : ‖y-y₀‖ ≤ 1) :
    weight (2*b) y x ≤ Real.exp (1/(4*b))*weight (4*b) y₀ x := by
  unfold weight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hx : ‖x-y₀‖ ≤ ‖x-y‖+1 := by
    have h := norm_add_le (x-y) (y-y₀)
    rw [sub_add_sub_cancel] at h
    exact h.trans (add_le_add_right hy _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h := sq_nonneg (‖x-y‖-1)
  have hh : ‖x-y₀‖^2 ≤ 2*‖x-y‖^2+2 := by nlinarith only [hsq,h]
  field_simp [hb.ne']
  linarith only [hh]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel_weight_polynomial_bound {b : ℝ} (hb : 0 < b) (y x : E) :
    (1+‖x-y‖^2)*weight b y x ≤ (1+4*b)*weight (2*b) y x := by
  let s := ‖x-y‖^2/(4*b)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have he : Real.exp (-s)*s ≤ 1 := by
    have H := mul_le_mul_of_nonneg_left (show s ≤ Real.exp s by linarith [Real.add_one_le_exp s])
      (Real.exp_pos (-s)).le
    rwa [← Real.exp_add,neg_add_cancel,Real.exp_zero] at H
  have hm : weight b y x = Real.exp (-s)*weight (2*b) y x := by
    unfold weight
    rw [← Real.exp_add]
    congr 1
    dsimp [s]
    ring
  have hlin : (1+‖x-y‖^2)*Real.exp (-s) ≤ 1+4*b := by
    rw [show ‖x-y‖^2 = 4*b*s by dsimp [s]; field_simp]
    have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
    nlinarith only [hh,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*b)]
  rw [hm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_time_mono_le {t b : ℝ} (ht : 0 < t) (hb : t ≤ b) (y x : E) :
    weight t y x ≤ weight b y x := by
  apply Real.exp_le_exp.mpr
  rw [neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left hb (by norm_num))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem prefactor_anti {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) :
    prefactor E t ≤ prefactor E a := by
  unfold prefactor
  have ht0 := ha.trans_le ht
  refine pow_le_pow_left₀ (by positivity) (inv_le_inv₀ (by positivity) (by positivity) |>.mpr ?_) _
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht (by positivity))

/-- On a compact positive time window and a unit ball of centers, one
integrable scalar envelope dominates the whole two-jet in space. -/
theorem kernel_spatial_envelope {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (y₀ : E) :
    ∃ B : E → ℝ, Integrable B volume ∧
      ∀ u ∈ Icc a b, ∀ y ∈ Metric.ball y₀ 1, ∀ x,
        ‖K u y x‖ ≤ B x ∧ ‖D u y x‖ ≤ B x ∧ ‖DD u y x‖ ≤ B x := by
  have hb := ha.trans_le hab
  let C := prefactor E a*(1+a⁻¹+(a⁻¹)^2)
  let M := C*(1+4*b)*Real.exp (1/(4*b))
  let B := fun x => M*weight (4*b) y₀ x
  have hW (x : E) : density (.dirac y₀) (4*b) x = prefactor E (4*b)*weight (4*b) y₀ x :=
    (K_eq_density (4*b) y₀ x).symm
  have hM : 0 ≤ M := by dsimp [M,C,prefactor]; positivity
  have hpf : 0 < prefactor E (4*b) := by unfold prefactor; positivity
  have hBi : Integrable B volume := by
    have h := (density_integrable_volume (.dirac y₀) (show 0 < 4*b by positivity)).const_mul
      (M/prefactor E (4*b))
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    change M/prefactor E (4*b)*density (.dirac y₀) (4*b) x = B x
    rw [hW]
    dsimp [B]
    field_simp
  refine ⟨B,hBi,fun u hu y hy x => ?_⟩
  have hu0 := ha.trans_le hu.1
  have hKA : 0 ≤ K u y x := by unfold K prefactor weight; positivity
  have hPa : 0 ≤ prefactor E a := by unfold prefactor; positivity
  have hK : K u y x ≤ prefactor E a*weight b y x :=
    mul_le_mul (prefactor_anti ha hu.1) (weight_time_mono_le hu0 hu.2 y x)
      (Real.exp_pos _).le hPa
  have hInv : u⁻¹ ≤ a⁻¹ := inv_le_inv₀ hu0 ha |>.mpr hu.1
  have hW0 : 0 ≤ prefactor E a*weight b y x := mul_nonneg hPa (Real.exp_pos _).le
  have hInv0 : 0 ≤ u⁻¹ := by positivity
  have hL : ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [innerSL_apply_norm,one_mul]
  let r := ‖x-y‖
  have hr : 0 ≤ r := norm_nonneg _
  have hr2 : r ≤ 1+r^2 := by nlinarith only [sq_nonneg (r-1)]
  have hh1 : 1 ≤ 1+u⁻¹+(u⁻¹)^2 := by linarith only [hInv0,sq_nonneg u⁻¹]
  have hh2 : 1 ≤ 1+r^2 := by linarith only [sq_nonneg r]
  have hU : K u y x*(1+u⁻¹+(u⁻¹)^2)*(1+r^2) ≤ B x := by
    calc
      _ ≤ (prefactor E a*weight b y x)*(1+a⁻¹+(a⁻¹)^2)*(1+r^2) := by
        gcongr
      _ = C*((1+r^2)*weight b y x) := by dsimp [C]; ring
      _ ≤ C*((1+4*b)*weight (2*b) y x) :=
        mul_le_mul_of_nonneg_left (kernel_weight_polynomial_bound hb y x) (by dsimp [C]; positivity)
      _ ≤ B x := by
        have h := kernel_shift_weight_bound (x:=x) hb (le_of_lt (show ‖y-y₀‖ < 1 from
          by simpa only [Metric.mem_ball,dist_eq_norm] using hy))
        dsimp [B,M]
        calc
          _ ≤ C*((1+4*b)*(Real.exp (1/(4*b))*weight (4*b) y₀ x)) := by gcongr
          _ = _ := by ring
  have hD : ‖D u y x‖ = K u y x*u⁻¹*r := by
    rw [D,norm_smul,innerSL_apply_norm,Real.norm_of_nonneg (div_nonneg hKA hu0.le),div_eq_mul_inv]
  have hDD : ‖DD u y x‖ ≤ K u y x*(u⁻¹+(u⁻¹)^2*r^2) := by
    have h1 : ‖(K u y x/u) • (-(I (E:=E)))‖ ≤ K u y x/u*1 := by
      refine (norm_smul_le (K u y x/u) (-(I (E:=E)))).trans ?_
      rw [Real.norm_of_nonneg (div_nonneg hKA hu0.le),norm_neg]
      exact mul_le_mul_of_nonneg_left hL (div_nonneg hKA hu0.le)
    have h2 : ‖(u⁻¹ • D u y x).smulRight (innerSL ℝ (x-y))‖ =
        (u⁻¹*(K u y x*u⁻¹*r))*r := by
      rw [ContinuousLinearMap.norm_smulRight_apply,norm_smul,
        Real.norm_of_nonneg hInv0,hD,innerSL_apply_norm]
    unfold DD
    refine (norm_add_le ((K u y x/u) • (-(I (E:=E))))
      ((u⁻¹ • D u y x).smulRight (innerSL ℝ (x-y)))).trans ?_
    calc
      _ ≤ K u y x/u*1+(u⁻¹*(K u y x*u⁻¹*r))*r := add_le_add h1 h2.le
      _ = _ := by rw [div_eq_mul_inv]; ring
  refine ⟨?_,?_,hDD.trans ?_⟩
  · rw [Real.norm_of_nonneg hKA]
    refine le_trans ?_ hU
    rw [mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (mul_le_mul hh1 hh2 (by norm_num) (zero_le_one.trans hh1)) hKA
  · rw [hD]
    refine le_trans ?_ hU
    calc
      _ ≤ K u y x*u⁻¹*(1+r^2) := mul_le_mul_of_nonneg_left hr2 (mul_nonneg hKA hInv0)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg u⁻¹]) hKA
  · refine le_trans ?_ hU
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hKA
    nlinarith only [sq_nonneg r,hInv0, mul_nonneg hInv0 (sq_nonneg r)]

end
end ColdStartV13.BoundedHeatKernel

#assert_standard_axioms ColdStartV13.BoundedHeatKernel.kernel_hasFDerivAt
#print axioms ColdStartV13.BoundedHeatKernel.kernel_hasFDerivAt
#assert_standard_axioms ColdStartV13.BoundedHeatKernel.kernel_derivative_hasFDerivAt
#print axioms ColdStartV13.BoundedHeatKernel.kernel_derivative_hasFDerivAt
#assert_standard_axioms ColdStartV13.BoundedHeatKernel.kernel_spatial_envelope
#print axioms ColdStartV13.BoundedHeatKernel.kernel_spatial_envelope
