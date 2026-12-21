import ColdStartV13.V13FallbackScalarTape

namespace ColdStartV13.V13FallbackScalarPolynomial

open Real
open ColdStartV13.VisitController ColdStartV13.VisitArithmetic
open ColdStartV13.V13FallbackScalarTape ColdStartV13.V13LargeConditionFallback
open ColdStartV13.RoundingCapExecution ColdStartV13.RoundingDyadicCap
open ColdStartV13.FallbackScheduleExecution ColdStartV13.ApproxLMCTransfer
open ColdStartV13.FallbackQueryAccounting

noncomputable section

/-- Uniform total scalar bound with the same explicit parameters as the
gradient oracle bound. Logs appear only in this proof's upper bounds. -/
theorem fallbackRun_scalar_polynomial {d : ℕ} {κ ε : ℝ}
    (hκ : 1 ≤ κ) (hε : 0 < ε) (hd : 1 ≤ d)
    (oracle : Vec d → Vec d) (x : Vec d) (l : List (Vec d))
    (hn : l.length = (scalarsRun d κ ε).value.p.steps) :
    let D : ℝ := d
    let u := fallbackPrecision D ε
    let Nmax := (scheduleC*(1+102400*scheduleK^3)^2*scheduleK^2/scheduleCstep+1)*u^20
    let jmax := (Real.log 32+2*Real.log κ+(schedulePower+11:ℕ)*Real.log u)/Real.log 2+1
    let rmax := 2+8*D^2*(Real.log (8*Real.sqrt κ)/Real.log 2+1)
    let scalarCap := 3*(Real.log (8*Real.sqrt κ)/Real.log 2+1)+7
    let fmax := 2*(D+1)*D*(jmax+1)
    ((fallbackRun oracle κ ε x l).tape.length : ℝ) ≤
      2*Nmax+3*jmax+scalarCap+190+D+4*D^2+rmax*(22*D^2+11*D+16) +
      Nmax*(D^2+9*D+4+(fmax+1)*(12*D^2+11*D+13)) := by
  intro D u Nmax jmax rmax scalarCap fmax
  let δ := ε/32
  let c := (scalarsRun d κ ε).value
  let h := fallbackH scheduleCstep D δ
  let N := fallbackN scheduleC D δ h u
  let ell := (u^(schedulePower+11))⁻¹
  let j := firstDyadic (2*(4*κ)^2/ell)
  have hδ : 0 < δ := by unfold δ; positivity
  have hu : 1 ≤ u := (by norm_num : (1:ℝ) ≤ 16).trans (le_max_right _ _)
  have hdu : D ≤ u := (le_max_left _ _).trans (le_max_left _ _)
  have hd' : 0 < D := by unfold D; exact_mod_cast (zero_lt_one.trans_le hd)
  obtain ⟨hc,_,hC,hK,_,_⟩ := calibration_constants
  have hδu : δ⁻¹ ≤ scheduleK*u := by
    unfold δ scheduleK
    rw [inv_div]
    have hh : ε⁻¹ ≤ u := (le_max_right _ _).trans (le_max_left _ _)
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 32)
  have hP : c.p = ⟨h,N,ell,j⟩ := by
    simp only [c,scalarsRun_value]
    exact paramsRun_exact D κ δ u
  have hN' : (N:ℝ) ≤ Nmax :=
    fallbackN_poly_bound hd' hdu hu hδ hK hδu hC hc
      (ColdStartV13.V13ExactLMCSchedule.fallbackChi_bound hd'.le hdu hδ hu hK.le hδu)
  have hj : (j:ℝ) ≤ jmax := by
    have h := paramsRun_cuts_log D (δ:=δ) hκ hu
    have he := congrArg Params.cuts (paramsRun_exact D κ δ u)
    change (paramsRun D κ δ u).value.cuts = j at he
    rwa [he] at h
  have hr : (c.cap : ℝ) ≤ rmax := by
    simp only [c,scalarsRun_value,roundLimitRun_value]
    exact publicRoundLimit_cost _ hκ
  have hs : ((roundLimitRun d κ).tape.length : ℝ) ≤ scalarCap := roundLimitRun_log_cost d hκ
  have hf : (c.fuel : ℝ) ≤ fmax := by
    simp only [c,scalarsRun_value]
    have hJ : (paramsRun D κ δ u).value.cuts = j := congrArg Params.cuts (paramsRun_exact D κ δ u)
    rw [hJ]
    push_cast
    exact mul_le_mul_of_nonneg_left (add_le_add hj le_rfl) (by positivity)
  have hbase := fallbackRun_cost oracle κ ε x l
  change (fallbackRun oracle κ ε x l).tape.length ≤
    2*c.p.steps+3*c.p.cuts+(roundLimitRun d κ).tape.length+190 + d+4*d^2+c.cap*(22*d^2+11*d+16) +
    l.length*(d^2+9*d+4+(c.fuel+1)*(12*d^2+11*d+13)) at hbase
  change l.length = c.p.steps at hn
  rw [hn,hP] at hbase
  have hcast : ((fallbackRun oracle κ ε x l).tape.length : ℝ) ≤
      2*(N:ℝ)+3*(j:ℝ)+(roundLimitRun d κ).tape.length+190 +D+4*D^2+c.cap*(22*D^2+11*D+16) +
       (N:ℝ)*(D^2+9*D+4+(c.fuel+1)*(12*D^2+11*D+13)) := by
    dsimp only [D]
    exact_mod_cast hbase
  have hround := mul_le_mul_of_nonneg_right hr (show 0 ≤ 22*D^2+11*D+16 by positivity)
  have hprox := mul_le_mul_of_nonneg_right (add_le_add hf (le_refl (1:ℝ)))
    (show 0 ≤ 12*D^2+11*D+13 by positivity)
  have hpath := mul_le_mul hN' (add_le_add (le_refl (D^2+9*D+4)) hprox)
    (show 0 ≤ D^2+9*D+4+(c.fuel+1)*(12*D^2+11*D+13) from by positivity)
    ((Nat.cast_nonneg N).trans hN')
  linarith only [hcast,hN',hj,hs,hround,hpath]

end
end ColdStartV13.V13FallbackScalarPolynomial
