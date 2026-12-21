import ColdStartV13.VisitTerminalDoubleLossEnergy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

namespace ColdStartV13.VisitTerminalRefreshPrecision

open Real
open ColdStartV13.VisitTerminalRankLift
noncomputable section

def refresh (s p : ℝ) : ℝ := exp (-2*s)*p/(1+(1-exp (-2*s))*p)

theorem refresh_den_pos {s p : ℝ} (hs : 0≤s) (hp : 0≤p) :
    0<1+(1-exp (-2*s))*p := by
  have hr : exp (-2*s)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith [mul_nonneg (sub_nonneg.mpr hr) hp]

theorem refresh_pos {s p : ℝ} (hs : 0≤s) (hp : 0<p) : 0<refresh s p :=
  div_pos (mul_pos (exp_pos _) hp) (refresh_den_pos hs hp.le)

theorem gain_refresh {s p : ℝ} (hs : 0≤s) (hp : 0<p) :
    gain (refresh s p)=exp (-s)*gain p := by
  have hg : 0≤gain p := Real.sqrt_nonneg _
  have hq := refresh_pos hs hp
  have hd := refresh_den_pos hs hp.le
  have hE : (exp (-s))^2=exp (-2*s) := by
    rw [pow_two,← exp_add]
    congr 1
    ring
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (exp_pos _).le hg)).mp
  rw [Real.sq_sqrt (div_nonneg hq.le (by linarith)),mul_pow,hE,
    show (gain p)^2=p/(1+p) from Real.sq_sqrt (div_nonneg hp.le (by linarith))]
  have hP : 0<1+p := by linarith
  let d := 1+(1-exp (-2*s))*p
  have hd0 : d≠0 := hd.ne'
  have hQ : 1+refresh s p=(1+p)/d := by
    apply (eq_div_iff hd0).mpr
    change (1+exp (-2*s)*p/d)*d=1+p
    rw [add_mul,one_mul,div_mul_cancel₀ _ hd0]
    dsimp [d]
    ring
  rw [hQ]
  change (exp (-2*s)*p/d)/((1+p)/d)=exp (-2*s)*(p/(1+p))
  field_simp [hd0,hP.ne']

theorem refresh_precision_deriv (s : ℝ) {p : ℝ} (hs : 0≤s) (hp : 0≤p) :
    HasDerivAt (refresh s) (exp (-2*s)/(1+(1-exp (-2*s))*p)^2) p := by
  have h := ((hasDerivAt_id p).const_mul (exp (-2*s))).div
    (((hasDerivAt_id p).const_mul (1-exp (-2*s))).const_add 1) (by
      simpa only [id,add_comm] using (refresh_den_pos hs hp).ne')
  convert h using 1
  · rfl
  · simp only [id,mul_one]
    congr 1
    ring

theorem refresh_time_deriv (p : ℝ) {s : ℝ} (hs : 0≤s) (hp : 0≤p) :
    HasDerivAt (fun t=>refresh t p)
      ((-2*p*(1+p))*(exp (-2*s)/(1+(1-exp (-2*s))*p)^2)) s := by
  have hE := ((hasDerivAt_id s).const_mul (-2:ℝ)).exp
  have hN := hE.mul_const p
  have hD := ((hE.const_sub 1).mul_const p).const_add 1
  have h := hN.div hD (by simpa only [id,add_comm] using (refresh_den_pos hs hp).ne')
  convert h using 1
  · rfl
  · simp only [id,mul_one]
    rw [← mul_div_assoc]
    congr 1
    ring

def pairing (B : ℝ→ℝ) (s p : ℝ) := exp (-s)*B (refresh s p)

/-- This is the exact OU refresh transport PDE for the manuscript's
terminal pairing after using the unchanged true pairing at the
attenuated precision. -/
theorem pairing_transport (B : ℝ→ℝ) {t p b : ℝ} (ht : 0≤t) (hp : 0≤p)
    (hB : HasDerivAt B b (refresh t p)) :
    deriv (fun s=>pairing B s p) t =
      -pairing B t p-2*p*(1+p)*deriv (pairing B t) p := by
  have hP := (hB.comp p (refresh_precision_deriv t ht hp)).const_mul (exp (-t))
  have hE := (hasDerivAt_id t).neg.exp
  have hT := hE.mul (hB.comp t (refresh_time_deriv p ht hp))
  have eP : HasDerivAt (pairing B t) _ p := hP
  have eT : HasDerivAt (fun s=>pairing B s p) _ t := hT
  rw [eP.deriv,eT.deriv]
  let Z := exp (-2*t)/(1+(1-exp (-2*t))*p)^2
  change exp (-t)*(-1)*B (refresh t p)+exp (-t)*(b*((-2*p*(1+p))*Z))=
    -(exp (-t)*B (refresh t p))-2*p*(1+p)*(exp (-t)*(b*Z))
  ring

#print axioms gain_refresh
#print axioms pairing_transport
end
end ColdStartV13.VisitTerminalRefreshPrecision
