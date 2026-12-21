import ColdStartV13.VisitTerminalRefreshBracket
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Prod

namespace ColdStartV13.VisitTerminalRefreshTimeCost
open Set Real MeasureTheory
open ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitTerminalRefreshPrecision
open ColdStartV13.VisitTerminalRefreshBracket
open scoped ContDiff
noncomputable section

def denom (t p : ℝ) : ℝ := 1+(1-exp (-2*t))*p

def precisionRate (B : ℝ→ℝ) (t p : ℝ) : ℝ :=
  (exp (-2*t)/denom t p^2)*deriv B (refresh t p)*exp (-t)

def timeRate (B : ℝ→ℝ) (t p : ℝ) : ℝ :=
  -pairing B t p-2*p*(1+p)*precisionRate B t p

theorem rates (B : ℝ→ℝ) (hB : ContDiffOn ℝ 1 B (Ioi 0))
    {t p : ℝ} (ht : 0≤t) (hp : 0<p) :
    HasDerivAt (pairing B t) (precisionRate B t p) p ∧
      HasDerivAt (fun s=>pairing B s p) (timeRate B t p) t := by
  have hr := refresh_pos ht hp
  have hD := ((hB.differentiableOn (by norm_num)) (refresh t p) hr).differentiableAt
    (Ioi_mem_nhds hr)
  have h := ((hD.hasDerivAt.comp p (refresh_precision_deriv t ht hp.le)).const_mul (exp (-t)))
  have hCoeff : precisionRate B t p =
      exp (-t)*(deriv B (refresh t p)*(exp (-2*t)/(1+(1-exp (-2*t))*p)^2)) := by
    unfold precisionRate denom
    ring
  have hP : HasDerivAt (pairing B t) (precisionRate B t p) p := by
    rw [hCoeff]
    exact h
  have hT := ((hasDerivAt_id t).neg.exp).mul (hD.hasDerivAt.comp t (refresh_time_deriv p ht hp.le))
  have he := pairing_transport B ht hp.le hD.hasDerivAt
  rw [hP.deriv] at he
  refine ⟨hP,?_⟩
  change HasDerivAt (fun s=>pairing B s p) (-pairing B t p-2*p*(1+p)*precisionRate B t p) t
  rw [←he]
  exact hT.differentiableAt.hasDerivAt

/-- The precision family and both actual scalar time/precision rates
are continuous on the closed physical rectangle. Only C¹ on positive
precision is used, never a quantitative p-derivative estimate. -/
theorem continuity (B : ℝ→ℝ) (hB : ContDiffOn ℝ 1 B (Ioi 0))
    {T L : ℝ} :
    let R := Icc (0:ℝ) T ×ˢ Icc (10:ℝ) (endPoint L)
    ContinuousOn (Function.uncurry (pairing B)) R ∧
      ContinuousOn (Function.uncurry (precisionRate B)) R ∧
      ContinuousOn (Function.uncurry (timeRate B)) R := by
  intro R
  let q := fun z : ℝ×ℝ => refresh z.1 z.2
  let D := fun z : ℝ×ℝ => denom z.1 z.2
  have hD : Continuous D := by dsimp [D,denom]; fun_prop
  have hDP (z : ℝ×ℝ) (hz : z∈R) : 0<D z :=
    refresh_den_pos hz.1.1 (by linarith only [hz.2.1])
  have hq : ContinuousOn q R := by
    change ContinuousOn (fun z : ℝ×ℝ=>exp (-2*z.1)*z.2/D z) R
    exact (by fun_prop : Continuous (fun z : ℝ×ℝ=>exp (-2*z.1)*z.2)).continuousOn.div
      hD.continuousOn (fun z hz=>(hDP z hz).ne')
  have hmap : MapsTo q R (Ioi 0) := fun z hz =>
    refresh_pos hz.1.1 (by linarith only [hz.2.1])
  have hPos : ContinuousOn (B ∘ q) R := hB.continuousOn.comp hq hmap
  have hDer : ContinuousOn (deriv B ∘ q) R :=
    (hB.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).comp hq hmap
  have he₁ : Continuous (fun z : ℝ×ℝ=>exp (-z.1)) := by fun_prop
  have he₂ : Continuous (fun z : ℝ×ℝ=>exp (-2*z.1)) := by fun_prop
  have hN : ContinuousOn (fun z : ℝ×ℝ=>exp (-2*z.1)/(D z)^2) R :=
    he₂.continuousOn.div (hD.continuousOn.pow 2) (fun z hz=>pow_ne_zero _ (hDP z hz).ne')
  have hPair : ContinuousOn (Function.uncurry (pairing B)) R := he₁.continuousOn.mul hPos
  have hP : ContinuousOn (Function.uncurry (precisionRate B)) R := (hN.mul hDer).mul he₁.continuousOn
  have hW : Continuous (fun z : ℝ×ℝ=>2*z.2*(1+z.2)) := by fun_prop
  exact ⟨hPair,hP,hPair.neg.sub (hW.continuousOn.mul hP)⟩

/-- The exact half-log refresh time costs O_L(ξ) times the already
priced pairing envelope on the original finite precision bracket. -/
theorem actual (B : ℝ→ℝ) (hB : ContDiffOn ℝ 1 B (Ioi 0)) {L ξ S : ℝ}
    (hL : 1≤L) (hξ : 0≤ξ) (hS : 0≤S)
    (hBound : ∀ t∈Icc 0 (log (1+ξ)/2), ∀ p∈Icc 10 (endPoint L), |pairing B t p|≤S) :
    |VisitPrecisionAverage.average L (pairing B (log (1+ξ)/2))-VisitPrecisionAverage.average L B|≤ budget L*(ξ/2)*S := by
  let T := log (1+ξ)/2
  let M := endPoint L
  let R := Icc (0:ℝ) T ×ˢ Icc (10:ℝ) M
  let F := fun t p => exp (-p)*timeRate B t p
  have hT : 0≤T := div_nonneg (log_nonneg (by linarith)) (by norm_num)
  have hTξ : T≤ξ/2 := by
    have hlog := log_le_sub_one_of_pos (show 0<1+ξ by linarith)
    dsimp [T]
    linarith
  have hM : 10≤M := by dsimp [M,endPoint]; linarith
  obtain ⟨hb,hp,ht⟩ := continuity B hB (T:=T) (L:=L)
  have hF : ContinuousOn (Function.uncurry F) R :=
    (by fun_prop : Continuous (fun z : ℝ×ℝ=>exp (-z.2))).continuousOn.mul ht
  have hFi : IntegrableOn (Function.uncurry F) (uIoc 0 T ×ˢ uIoc 10 M) := by
    apply (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    rw [uIoc_of_le hT,uIoc_of_le hM]
    exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hrβ (p : ℝ) : pairing B 0 p=B p := by simp [pairing,refresh]
  have hft (p : ℝ) (hp' : p∈Icc 10 M) : (∫ t in (0:ℝ)..T,F t p) =
      exp (-p)*pairing B T p-exp (-p)*B p := by
    have hint : IntervalIntegrable (fun t=>F t p) volume 0 T :=
      (hF.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht' => show (t,p)∈R from ⟨ht',hp'⟩)).intervalIntegrable_of_Icc hT
    have hprim (t : ℝ) (ht' : t∈uIcc (0:ℝ) T) :
        HasDerivAt (fun u=>exp (-p)*pairing B u p) (F t p) t := by
      have ht0 : t∈Icc 0 T := by simpa only [uIcc_of_le hT] using ht'
      exact ((rates B hB ht0.1 (by linarith [hp'.1])).2.const_mul (exp (-p)))
    simpa only [hrβ] using intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint
  have hswap : (∫ t in (0:ℝ)..T,∫ p in (10:ℝ)..M,F t p) =
      ∫ p in (10:ℝ)..M,exp (-p)*pairing B T p-exp (-p)*B p := by
    rw [intervalIntegral_intervalIntegral_swap hFi]
    apply intervalIntegral.integral_congr
    intro p hp'
    exact hft p (by simpa only [uIcc_of_le hM] using hp')
  have hs (t : ℝ) (ht' : t∈Icc 0 T) :
      |VisitPrecisionAverage.average L (timeRate B t)|≤budget L*S := by
    have hb' : ContinuousOn (pairing B t) (Icc 10 M) :=
      hb.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun p hp' => show (t,p)∈R from ⟨ht',hp'⟩)
    have hp' : ContinuousOn (precisionRate B t) (Icc 10 M) :=
      hp.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun p hp' => show (t,p)∈R from ⟨ht',hp'⟩)
    exact rate_bound (pairing B t) (precisionRate B t) (timeRate B t) hL hS hb' hp'
      (fun p hp' => (rates B hB ht'.1 (by linarith [hp'.1])).1) (fun _ _=>rfl) (hBound t ht')
  have hA : (∫ t in (0:ℝ)..T,VisitPrecisionAverage.average L (timeRate B t)) =
      VisitPrecisionAverage.average L (pairing B T)-VisitPrecisionAverage.average L B := by
    have hw : ∀ t∈Icc (0:ℝ) T,
        IntervalIntegrable (fun p=>exp (-p)*pairing B t p) volume 10 M := by
      intro t ht'
      have h : ContinuousOn (pairing B t) (Icc 10 M) :=
        hb.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun p hp' => show (t,p)∈R from ⟨ht',hp'⟩)
      exact ((by fun_prop : Continuous (fun p : ℝ=>exp (-p))).continuousOn.mul
        h).intervalIntegrable_of_Icc hM
    have hB' : IntervalIntegrable (fun p=>exp (-p)*B p) volume 10 M := by
      simpa only [hrβ] using hw 0 ⟨le_rfl,hT⟩
    unfold VisitPrecisionAverage.average
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const,hswap,intervalIntegral.integral_sub (hw T ⟨hT,le_rfl⟩) hB']
    ring
  have hi : IntervalIntegrable (fun t=>VisitPrecisionAverage.average L (timeRate B t)) volume 0 T := by
    have hi' : Integrable (Function.uncurry F)
        ((volume.restrict (uIoc 0 T)).prod (volume.restrict (uIoc 10 M))) := by
      rwa [Measure.prod_restrict,←Measure.volume_eq_prod,←IntegrableOn]
    have h := hi'.integral_prod_left.mul_const (normalization L)⁻¹
    rw [intervalIntegrable_iff]
    apply h.congr
    exact ae_of_all _ fun t => by
      change (∫ y in uIoc (10:ℝ) M, exp (-y)*timeRate B t y)*(normalization L)⁻¹ =
        (∫ y in (10:ℝ)..M, exp (-y)*timeRate B t y)/normalization L
      rw [uIoc_of_le hM,intervalIntegral.integral_of_le hM,div_eq_mul_inv]
  have hFinal : |∫ t in (0:ℝ)..T, VisitPrecisionAverage.average L (timeRate B t)|≤ T*(budget L*S) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hT).trans ?_
    have h := intervalIntegral.integral_mono_on hT hi.abs
      (intervalIntegrable_const (c:=budget L*S)) hs
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using h
  rw [←hA]
  exact hFinal.trans (by
    have hb0 : 0≤budget L := by unfold budget; positivity
    calc
      _ ≤ (ξ/2)*(budget L*S) := mul_le_mul_of_nonneg_right hTξ (mul_nonneg hb0 hS)
      _ = _ := by ring)

/-- Use exactly the two nonnegative pre-refresh heat charges. The
scheduled comparison only needs ξ ≲ b² and ξ≤1. -/
theorem heat_charge {ξ b I K G M : ℝ}
    (hξ : 0≤ξ) (hξ₁ : ξ≤1) (hM : 0≤M) (hξb : ξ≤M*b^2)
    (hI : 0≤I) (hK : 0≤K) (hG : b^2/2*I+ξ/(1+ξ)*K≤G) :
    ξ*(I+K)≤2*(M+1)*G := by
  have hd : 0<1+ξ := by linarith
  have hI₁ : b^2/2*I≤G :=
    (le_add_of_nonneg_right (mul_nonneg (div_nonneg hξ hd.le) hK)).trans hG
  have hK₁ : ξ/(1+ξ)*K≤G :=
    (le_add_of_nonneg_left (mul_nonneg (by positivity) hI)).trans hG
  have hG₀ : 0≤G := le_trans (by positivity) hI₁
  have hI₂ : ξ*I≤2*M*G := calc
    _ ≤ (M*b^2)*I := mul_le_mul_of_nonneg_right hξb hI
    _ = (2*M)*(b^2/2*I) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hI₁ (by positivity)
  have hK₂ : ξ*K≤2*G := calc
    _ = (1+ξ)*(ξ/(1+ξ)*K) := by field_simp [hd.ne']
    _ ≤ (1+ξ)*G := mul_le_mul_of_nonneg_left hK₁ hd.le
    _ ≤ 2*G := mul_le_mul_of_nonneg_right (by linarith) hG₀
  linarith

end
end ColdStartV13.VisitTerminalRefreshTimeCost
#print axioms ColdStartV13.VisitTerminalRefreshTimeCost.actual
#print axioms ColdStartV13.VisitTerminalRefreshTimeCost.heat_charge
