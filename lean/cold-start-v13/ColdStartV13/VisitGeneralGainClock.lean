import ColdStartV13.VisitRetainedOUTimeBudget
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.MeanValue
namespace ColdStartV13.VisitGeneralGainClock
open MeasureTheory ProbabilityTheory Set Real
open ColdStartV13.VisitRetainedOUTimeBudget ColdStartV13.OURetainedMark
open scoped ENNReal
noncomputable section

/-- Raw lower rate of the manuscript log-gain. No inverse clock,
Jacobian transfer, or integrated derivative estimate is an assumption. -/
structure Window (gain speed : ℝ→ℝ) (a v m : ℝ) : Prop where
  start : 0<a
  gap : a+1<v
  rate : 0<m
  positive : ∀p∈Icc a v, 0<gain p
  derivative : ∀p∈Icc a v, HasDerivWithinAt (fun q => log (gain q)) (speed p) (Icc a v) p
  lower : ∀p∈Icc a v, m/p^2≤speed p

def time (gain : ℝ→ℝ) (v p : ℝ) := log (gain v)-log (gain p)

theorem speed_floor {gain speed : ℝ→ℝ} {a v m : ℝ} (w : Window gain speed a v m)
    {p : ℝ} (hp : p∈Icc a v) : 0<m/v^2 ∧ m/v^2≤speed p := by
  have hp0 := w.start.trans_le hp.1
  have hv := hp0.trans_le hp.2
  exact ⟨by positivity [w.rate],(div_le_div_of_nonneg_left w.rate.le (sq_pos_of_pos hp0)
    (pow_le_pow_left₀ hp0.le hp.2 2)).trans (w.lower p hp)⟩
theorem log_strictMono {gain speed : ℝ→ℝ} {a v m : ℝ} (w : Window gain speed a v m) :
    StrictMonoOn (fun p => log (gain p)) (Icc a v) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x hx => (w.derivative x hx).continuousWithinAt)
  intro x hx
  have h := interior_subset hx
  rw [((w.derivative x h).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).deriv]
  exact (speed_floor w h).1.trans_le (speed_floor w h).2
theorem attenuation {gain speed : ℝ→ℝ} {a v m : ℝ} (w : Window gain speed a v m)
    {p : ℝ} (hp : p∈Icc a (a+1)) :
    0<time gain v p ∧ exp (-time gain v p)*gain v=gain p := by
  have hv := w.gap
  have hpa : p∈Icc a v := ⟨hp.1,(hp.2.trans hv.le)⟩
  have hvv : v∈Icc a v := ⟨by linarith,le_rfl⟩
  refine ⟨sub_pos.mpr (log_strictMono w hpa hvv (hp.2.trans_lt hv)),?_⟩
  rw [time,neg_sub,exp_sub,exp_log (w.positive _ hpa),exp_log (w.positive _ hvv),div_mul_cancel₀ _ (w.positive _ hvv).ne']
theorem transfer {gain speed : ℝ→ℝ} {a v m : ℝ} (w : Window gain speed a v m)
    (F : ℝ→ℝ≥0∞) : (∫⁻p in Icc a (a+1), F (time gain v p)) ≤
      ENNReal.ofReal (v^2/m)*(∫⁻t in Ioi (0:ℝ), F t) := by
  let D := Icc a (a+1)
  let t := time gain v
  have hsub : D⊆Icc a v := Icc_subset_Icc_right w.gap.le
  have hv : 0<v := by linarith [w.start,w.gap]
  have hm := w.rate
  have hspeed : ∀p∈D, 1≤(v^2/m)*|-(speed p)| := by
    intro p hp
    have hh := speed_floor w (hsub hp)
    rw [abs_neg,abs_of_nonneg (hh.1.le.trans hh.2)]
    calc
      (1:ℝ) = v^2/m*(m/v^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hh.2 (by positivity)
  have hd : ∀p∈D, HasDerivWithinAt t (-speed p) D p := by
    intro p hp
    change HasDerivWithinAt (fun r => log (gain v)-log (gain r)) (-speed p) D p
    exact ((w.derivative p (hsub hp)).mono hsub).const_sub _
  have hinj : InjOn t D := by
    intro p hp q hq he
    apply (log_strictMono w).injOn (hsub hp) (hsub hq)
    dsimp [t,time] at he
    linarith
  have him : t '' D ⊆ Ioi (0:ℝ) := by rintro _ ⟨p,hp,rfl⟩; exact (attenuation w hp).1
  have hJac := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Icc (a:=a) (b:=a+1)) hd hinj F
  calc
    _ ≤ ∫⁻p in D, ENNReal.ofReal (v^2/m)*(ENNReal.ofReal |-(speed p)| *F (t p)) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro p hp
      rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
      exact le_mul_of_one_le_left' (by simpa using ENNReal.ofReal_le_ofReal (hspeed p hp))
    _ = ENNReal.ofReal (v^2/m)*(∫⁻p in D, ENNReal.ofReal |-(speed p)| *F (t p)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by rw [←hJac]; exact mul_le_mul_right (lintegral_mono_set him) _
end
end ColdStartV13.VisitGeneralGainClock
#print axioms ColdStartV13.VisitGeneralGainClock.transfer
#print axioms ColdStartV13.VisitGeneralGainClock.attenuation
