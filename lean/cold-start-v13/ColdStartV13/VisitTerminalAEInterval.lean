import ColdStartV13.VisitCoefficientInterval
/-! Almost-everywhere speed version: smoothness of the compact residual
is pointwise, but its integrated material-energy payment is needed only
for almost every intermediate time. -/
namespace ColdStartV13.VisitTerminalAEInterval
open MeasureTheory Set Filter
noncomputable section

open private cauchy from ColdStartV13.VisitCoefficientInterval

theorem endpoint (E K : ℝ→ℝ) {a b : ℝ} (hab : a≤b)
    (hn : ∀ s∈Icc a b,0≤E s) (hK : IntegrableOn K (Ioc a b))
    (hdiff : ∀ δ>0,∀ t∈Icc a b, DifferentiableAt ℝ (fun s => Real.sqrt (E s+δ)) t)
    (hs : ∀ δ>0,∀ᵐ t ∂volume.restrict (Ioc a b), |deriv (fun s => Real.sqrt (E s+δ)) t|^2 ≤ K t) :
    E b ≤ 2*E a+2*(b-a)*(∫ s in Ioc a b,K s) := by
  let law := (volume : Measure ℝ).restrict (Ioc a b)
  have hA := hn a ⟨le_rfl,hab⟩
  have hB := hn b ⟨hab,le_rfl⟩
  have hd (δ : ℝ) (hδ : 0<δ) : E b ≤ 2*E a+2*(b-a)*(∫ s in Ioc a b,K s)+δ := by
    let f := fun s => Real.sqrt (E s+δ)
    have hD : ∀ s∈Icc a b,DifferentiableAt ℝ f s := hdiff δ hδ
    have hpay : ∀ᵐ s ∂law,(deriv f s)^2≤K s :=
      (hs δ hδ).mono (fun s h=>by simpa only [sq_abs] using h)
    have hi : Integrable (fun s => (deriv f s)^2) law := hK.mono'
      ((measurable_deriv f).pow_const 2).aestronglyMeasurable (hpay.mono (fun s hv => by rwa [Real.norm_of_nonneg (sq_nonneg _)]))
    have hd2 : MemLp (deriv f) 2 law := (memLp_two_iff_integrable_sq (measurable_deriv f).aestronglyMeasurable).mpr hi
    have : IsFiniteMeasure law := by dsimp [law];infer_instance
    have hconst : MemLp (fun _ : ℝ => (1:ℝ)) 2 law := memLp_const 1
    have hcs := cauchy law hconst hd2
    have hcsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hmass : (∫ _ : ℝ, (1:ℝ)^2 ∂law)=b-a := by
      simp [law,measureReal_def,Real.volume_Ioc,sub_nonneg.mpr hab]
    simp only [one_mul,hmass,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hab),
      Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),sq_abs] at hcsq
    have hi1 : IntervalIntegrable (deriv f) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hd2.integrable (by norm_num))
    have hft := intervalIntegral.integral_deriv_eq_sub
      (fun s h => hD s ((uIcc_of_le hab) ▸ h)) hi1
    rw [intervalIntegral.integral_of_le hab] at hft
    change (∫ s,deriv f s ∂law) = f b-f a at hft
    rw [hft] at hcsq
    have hk := (mul_le_mul_of_nonneg_left (integral_mono_ae hi hK hpay) (sub_nonneg.mpr hab))
    have hfin : (f b-f a)^2 ≤ (b-a)*(∫ s in Ioc a b,K s) := hcsq.trans hk
    have ha : (f a)^2=E a+δ := Real.sq_sqrt (by linarith)
    have hb : (f b)^2=E b+δ := Real.sq_sqrt (by linarith)
    nlinarith [sq_nonneg (f b-2*f a)]
  exact le_of_forall_pos_le_add hd
end
end ColdStartV13.VisitTerminalAEInterval
#print axioms ColdStartV13.VisitTerminalAEInterval.endpoint

