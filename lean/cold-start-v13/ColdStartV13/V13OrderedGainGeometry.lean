import ColdStartV13.V13GainPhysicalSolution
import ColdStartV13.VisitGrid

/-!
# Exact mass and radius for the manuscript's ordered two-leg gains

The unit path interval is split into two halves; the vertical gain
travels first, then the horizontal gain. This is a reparametrization of
the two separate unit legs in Appendix A.
-/

namespace ColdStartV13.V13OrderedGainGeometry

open Set MeasureTheory Finset
open ColdStartV13.CumulantMajorant ColdStartV13.ImplicitRowVolterra
open ColdStartV13.VisitShift ColdStartV13.VisitGrid

noncomputable section

def vertRamp (u : ℝ) := min (2*u) 1
def horizRamp (u : ℝ) := max (2*u-1) 0

/-- false is horizontal, true vertical (Appendix A orders them vertically first). -/
def orderedGain (t θ : ℝ) : Bool→C(UnitInterval,ℝ)
  | false => ⟨fun u=>t*horizRamp (u:ℝ),continuous_const.mul
      (((continuous_const.mul continuous_subtype_val).sub continuous_const).max continuous_const)⟩
  | true => ⟨fun u=>θ*vertRamp (u:ℝ),continuous_const.mul
      ((continuous_const.mul continuous_subtype_val).min continuous_const)⟩

def leg (j : Bool) : Set ℝ :=
  if j then Icc 0 (1/2) else Icc (1/2) 1

def slope (t θ : ℝ) (j : Bool) : ℝ→ℝ :=
  (leg j).indicator (fun _=>if j then 2*θ else 2*t)

def width (r t θ : ℝ) : C(UnitInterval,ℝ) :=
  ⟨fun u=>r*Real.sqrt (1-(orderedGain t θ false u)^2-(orderedGain t θ true u)^2),
    continuous_const.mul (((continuous_const.sub ((orderedGain t θ false).continuous.pow 2)).sub
      ((orderedGain t θ true).continuous.pow 2)).sqrt)⟩

theorem ramp_bounds (u : UnitInterval) :
    0≤vertRamp (u:ℝ) ∧ vertRamp (u:ℝ)≤1 ∧
    0≤horizRamp (u:ℝ) ∧ horizRamp (u:ℝ)≤1 := by
  exact ⟨le_min (by linarith [u.2.1]) zero_le_one,min_le_right _ _,
    le_max_right _ _,max_le (by linarith [u.2.2]) zero_le_one⟩

theorem orderedGain_sq_le (t θ : ℝ) (u : UnitInterval) :
    (orderedGain t θ false u)^2≤t^2 ∧ (orderedGain t θ true u)^2≤θ^2 := by
  obtain ⟨hv0,hv1,hh0,hh1⟩:=ramp_bounds u
  change (t*horizRamp (u:ℝ))^2≤t^2 ∧ (θ*vertRamp (u:ℝ))^2≤θ^2
  rw [mul_pow,mul_pow]
  exact ⟨mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hh0 hh1),
    mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hv0 hv1)⟩

theorem orderedGain_bound {t θ : ℝ} (hg : t^2+θ^2≤1) (u : UnitInterval) :
    energy (fun j=>orderedGain t θ j u)≤1 := by
  obtain ⟨ht,hθ⟩:=orderedGain_sq_le t θ u
  rw [energy,Fintype.sum_bool]
  linarith

theorem width_bounds {r t θ : ℝ} (hr : 0<r) (hr1 : r≤1) (hg : t^2+θ^2<1)
    (u : UnitInterval) :
    0<r*radial t θ ∧ r*radial t θ≤width r t θ u ∧ width r t θ u≤1 := by
  have harg : 0<1-t^2-θ^2 := by linarith
  obtain ⟨ht,hθ⟩:=orderedGain_sq_le t θ u
  have hb : 1-(orderedGain t θ false u)^2-(orderedGain t θ true u)^2≤1 :=
    by nlinarith
  exact ⟨mul_pos hr (Real.sqrt_pos.2 harg),
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hr.le,
    (mul_le_of_le_one_right hr.le (Real.sqrt_le_one.2 hb)).trans hr1⟩

private theorem slope_data (t θ : ℝ) (j : Bool) :
    IntegrableOn (slope t θ j) (Icc 0 1) volume ∧
      (∫ u in Icc (0:ℝ) 1, |slope t θ j u|)=|if j then θ else t| := by
  have hl : MeasurableSet (leg j) := by cases j <;> exact measurableSet_Icc
  have hsub : leg j ⊆ Icc (0:ℝ) 1 := by
    cases j <;> intro u huv <;> constructor <;> have hh := huv.1 <;> have hh' := huv.2 <;> linarith
  let c : ℝ := if j then 2*θ else 2*t
  have hi : IntegrableOn (fun _ : ℝ=>c) (leg j) volume := by
    cases j <;> exact integrableOn_const (measure_Icc_lt_top (μ:=volume)).ne
  have he : (∫ u in Icc (0:ℝ) 1, |slope t θ j u|)= ∫ _ in leg j, |c| := by
    have hh (u : ℝ) : |slope t θ j u| = (leg j).indicator (fun _=>|c|) u := by
      by_cases hu : u ∈ leg j <;> simp [slope,c,hu]
    simp_rw [hh,integral_indicator hl,Measure.restrict_restrict hl,
      inter_eq_left.mpr hsub]
  refine ⟨(integrable_indicator_iff hl).2 hi |>.integrableOn,he.trans ?_⟩
  cases j <;> rw [setIntegral_const] <;>
    norm_num [leg,Real.volume_real_Icc,c,abs_mul] <;> ring

theorem slope_integrable (t θ : ℝ) (j : Bool) :
    IntegrableOn (slope t θ j) (Icc 0 1) volume := (slope_data t θ j).1

theorem slope_abs_mass (t θ : ℝ) (j : Bool) :
    (∫ u in Icc (0:ℝ) 1, |slope t θ j u|)=|if j then θ else t| := (slope_data t θ j).2

theorem signed_kernel_mass {r : ℝ} (_hr : 0<r) (t θ : ℝ) :
    (∑ j,‖-(r^2) • orderedGain t θ j‖ * ∫ u in Icc (0:ℝ) 1,|slope t θ j u|)
      ≤ r^2*(t^2+θ^2) := by
  have hgn (j : Bool) : ‖orderedGain t θ j‖≤|if j then θ else t| := by
    apply (ContinuousMap.norm_le _ (abs_nonneg _)).2
    intro u
    obtain ⟨hv0,hv1,hh0,hh1⟩:=ramp_bounds u
    cases j
    · change ‖t*horizRamp (u:ℝ)‖≤|t|
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hh0]
      exact mul_le_of_le_one_right (abs_nonneg _) hh1
    · change ‖θ*vertRamp (u:ℝ)‖≤|θ|
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hv0]
      exact mul_le_of_le_one_right (abs_nonneg _) hv1
  simp_rw [slope_abs_mass,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sq_nonneg r)]
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  calc
    _ ≤ r^2 * |θ| * |θ| + r^2 * |t| * |t| :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgn true) (sq_nonneg r))
        (abs_nonneg _)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgn false)
        (sq_nonneg r)) (abs_nonneg _))
    _ = _ := by rw [mul_assoc,mul_assoc,← sq,← sq,sq_abs,sq_abs,add_comm (t^2) (θ^2),mul_add]

/-- The grade and angular map are the actual VisitGrid maps used
at every local table node; the result also covers the whole cube. -/
theorem graded_gain_disk {R L v z : ℝ} (p : ℕ) (hR : 0<R) (hR1 : R≤1/2)
    (hL : 2≤L) (hv : v∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let t := time p R v
    let θ := tilt R L z
    t^2+θ^2<1 ∧ R/Real.sqrt 2≤radial t θ := by
  intro t θ
  have ht := time_bounds p R hv.1 hv.2
  have hg : Geometry R L t θ := ⟨hR,hR1,hL,ht.1,ht.2,tilt_abs (by linarith) hz.1 hz.2⟩
  have hp : 0<radial t θ := (div_pos hR (Real.sqrt_pos.2 (by norm_num))).trans_le hg.radial_bounds.2.1
  exact ⟨by nlinarith [hg.radial_bounds.1,sq_pos_of_pos hp],hg.radial_bounds.2.1⟩

theorem manuscript_kernel_small {A K : ℕ} (hK : 1≤K) (hn : 2≤Precision.n A K)
    (hA : 5≤A) : (Precision.a A K)*3 ≤ 1/8 := by
  have hq := (VisitScales.schedule_q hK hn)
  have hpow : Precision.q A K ^ A ≤ (1/2:ℝ)^5 :=
    (pow_le_pow_of_le_one hq.1.le (hq.2.1.trans (by norm_num)) hA).trans
      (pow_le_pow_left₀ hq.1.le hq.2.1 5)
  unfold Precision.a
  norm_num at hpow ⊢
  linarith

end
end ColdStartV13.V13OrderedGainGeometry
