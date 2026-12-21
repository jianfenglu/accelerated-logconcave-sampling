import ColdStartV13.V0106MovingBracket
import Mathlib.Tactic.FieldSimp

/-! The half-log OU precision-change cost does not require differentiability
of the pre-refresh physical pairing. Use a change of variables on the
truncated exponential weight, accounting for both moving endpoints. -/
namespace ColdStartV13.V0106RefreshWeight
open MeasureTheory Set Real
noncomputable section

def refresh (t p : ℝ) : ℝ := exp (-2*t)*p/(1+(1-exp (-2*t))*p)
private theorem refresh_den_pos {t p : ℝ} (ht : 0≤t) (hp : 0≤p) :
    0<1+(1-exp (-2*t))*p := by
  have h : exp (-2*t)≤1 := exp_le_one_iff.mpr (by linarith)
  linarith only [mul_nonneg (sub_nonneg.mpr h) hp]
private theorem exp_weight {x y : ℝ} (hy : 0≤y) (hxy : y≤x) :
    |exp (-x)-exp (-y)|≤x-y := by
  rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr (neg_le_neg hxy)))]
  have hx : exp (-x)=exp (-y)*exp (y-x) := by rw [←exp_add]; congr 1; ring
  have he : exp (-y)≤1 := exp_le_one_iff.mpr (by linarith)
  rw [hx]
  calc
    _ = exp (-y)*(1-exp (y-x)) := by ring
    _ ≤ 1-exp (y-x) := mul_le_of_le_one_left (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) he
    _ ≤ x-y := by linarith [add_one_le_exp (y-x)]

/-- Displacement, derivative loss and monotonicity for the same
fractional-linear map, valid on the entire positive interval. -/
theorem geometry {t p M : ℝ} (ht : 0≤t) (hp : 0≤p) (hM : p≤M) :
    let k := exp (-2*t)
    let D := 1+(1-k)*p
    let v := k/D^2
    let r := refresh t p
    0≤r ∧ r≤p ∧ p-r≤2*t*M*(1+M) ∧ 0≤v ∧ v≤1 ∧ 1-v≤2*t*(1+2*M) := by
  intro k D v r
  have hk : 0<k := exp_pos _
  have hk1 : k≤1 := exp_le_one_iff.mpr (by linarith)
  have hkt : 1-k≤2*t := by dsimp [k]; linarith [add_one_le_exp (-2*t)]
  have hu := sub_nonneg.mpr hk1
  have hD : 1≤D := by dsimp [D]; linarith [mul_nonneg hu hp]
  have hD0 : 0<D := zero_lt_one.trans_le hD
  have hs : 1≤D^2 := by nlinarith only [hD,mul_nonneg (sub_nonneg.mpr hD) (by linarith : 0≤D+1)]
  have hgap : p-r=(1-k)*p*(1+p)/D := by
    change p-k*p/D=_
    field_simp [hD0.ne']
    dsimp only [D]
    ring
  have hn : 0≤(1-k)*p*(1+p) := by positivity
  have hnorm : (1-k)*p*(1+p)≤2*t*M*(1+M) :=
    mul_le_mul (mul_le_mul hkt hM hp (by positivity)) (by linarith) (by positivity)
      (by have := hp.trans hM; positivity)
  have hv : 0≤v := div_nonneg hk.le (sq_nonneg _)
  have hv1 : v≤1 := (div_le_one₀ (sq_pos_of_pos hD0)).2 (hk1.trans hs)
  have hv' : 1-v≤(1-k)+2*(D-1) := by
    change 1-k/D^2≤_
    have h : 1-((1-k)+2*(D-1))≤k/D^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hD0)).2
      nlinarith only [mul_nonneg hu (sub_nonneg.mpr hs),
        mul_nonneg (sq_nonneg (D-1)) (show 0≤2*D+1 by linarith)]
    linarith only [h]
  have hd : D-1≤2*t*M := by
    dsimp only [D]
    linarith only [mul_le_mul hkt hM hp (by positivity : 0≤2*t)]
  refine ⟨div_nonneg (mul_nonneg hk.le hp) hD0.le,sub_nonneg.mp ?_,?_,hv,hv1,?_⟩
  · rw [hgap]; positivity
  · rw [hgap]
    exact (div_le_self hn hD).trans hnorm
  · nlinarith only [hv',hd,hkt]

private theorem monotone {t : ℝ} (ht : 0≤t) {x y : ℝ} (hx : 0≤x) (hxy : x≤y) :
    refresh t x≤refresh t y := by
  unfold refresh
  apply (div_le_div_iff₀ (refresh_den_pos ht hx) (refresh_den_pos ht (hx.trans hxy))).2
  nlinarith only [mul_nonneg (exp_pos (-2*t)).le (sub_nonneg.mpr hxy)]

def coeff (M : ℝ) : ℝ := (1+2*M*(1+M)+2*(1+2*M))*(M-10)+4*M*(1+M)

theorem actual (B : ℝ→ℝ) (hB : Measurable B) {t M S : ℝ} (ht : 0≤t) (hM : 10≤M)
    (hDer : ∀ p∈Ioo 10 M, HasDerivAt (refresh t) (exp (-2*t)/(1+(1-exp (-2*t))*p)^2) p)
    (hS : 0≤S) (hb : ∀u∈Icc (refresh t 10) M, |B u|≤S) :
    |(∫p in (10:ℝ)..M, exp (-p)*(exp (-t)*B (refresh t p)))-
      (∫p in (10:ℝ)..M,exp (-p)*B p)|≤t*S*coeff M := by
  let f := refresh t
  let D := fun p : ℝ=>1+(1-exp (-2*t))*p
  let v := fun p=>exp (-2*t)/(D p)^2
  let G := fun x=>exp (-x)*B x
  let W := fun p=>exp (-p)*(exp (-t)*B (f p))
  let δ := (1+2*M*(1+M)+2*(1+2*M))*t*S
  have h0 : 0≤M := by linarith
  have htM := geometry ht (by norm_num : (0:ℝ)≤10) hM
  have hMM := geometry ht h0 (le_rfl (a:=M))
  have hD : ∀p∈Icc (10:ℝ) M,0<D p := fun p hp=>refresh_den_pos ht (by linarith [hp.1])
  have hm : Measurable f := by unfold f refresh; fun_prop
  have hv : Measurable v := by unfold v D; fun_prop
  have hG : Measurable G := (by fun_prop : Measurable (fun p:ℝ=>exp (-p))).mul hB
  have hW : Measurable W := (by fun_prop : Measurable (fun p:ℝ=>exp (-p))).mul (measurable_const.mul (hB.comp hm))
  have hR : Measurable (fun x=>G (f x)*v x) := (hG.comp hm).mul hv
  have hwb {u : ℝ} (hu:0≤u) : exp (-u)≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have hbG : ∀u∈Icc (f 10) M,|G u|≤S := by
    intro u hu
    change |exp (-u)*B u|≤_
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hwb (htM.1.trans hu.1))).trans (hb _ hu)
  have mapin (p : ℝ) (hp:p∈Icc 10 M) : f p∈Icc (f 10) M :=
    ⟨monotone ht (by norm_num) hp.1,(geometry ht (by linarith [hp.1]) hp.2).2.1.trans hp.2⟩
  have hWi : IntervalIntegrable W volume 10 M := by
    apply V0106MovingBracket.bounded_interval hM hW
    intro x hx
    change |exp (-x)*(exp (-t)*B (f x))|≤S
    rw [abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (mul_nonneg (exp_pos _).le (abs_nonneg _)) (hwb (by linarith [hx.1]))).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (hwb ht)).trans (hb _ (mapin x hx)))
  have hRi : IntervalIntegrable (fun x=>G (f x)*v x) volume 10 M := by
    apply V0106MovingBracket.bounded_interval hM hR
    intro x hx
    obtain ⟨_,_,_,h1,h2,_⟩ := geometry ht (by linarith [hx.1] : 0≤x) hx.2
    rw [abs_mul,abs_of_nonneg (show 0≤v x from h1)]
    exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans (hbG _ (mapin x hx))
  have hf : ContinuousOn f (Icc 10 M) := (by fun_prop : Continuous (fun p:ℝ=>exp (-2*t)*p)).continuousOn.div
    (by unfold D; fun_prop : Continuous D).continuousOn (fun p hp=>(hD p hp).ne')
  have hd : ∀x∈Ioo 10 M,HasDerivAt f (v x) x := hDer
  have hp : ∀x∈Ioo 10 M,0≤v x := fun x hx=>div_nonneg (exp_nonneg _) (sq_nonneg _)
  have hΔ : ∀x∈Icc 10 M, |W x-G (f x)*v x|≤δ := by
    intro x hx
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := geometry ht (by linarith [hx.1] : 0≤x) hx.2
    have hdiff := exp_weight (y:=f x) h1 h2
    have hw := hwb (by linarith [hx.1] : 0≤x)
    have htw := hwb ht
    have htb : 1-exp (-t)≤t := by linarith [add_one_le_exp (-t)]
    have he : exp (-x)*(1-exp (-t))≤t :=
      (mul_le_of_le_one_left (sub_nonneg.mpr htw) hw).trans htb
    have he' : exp (-(f x))*(1-v x)≤2*t*(1+2*M) :=
      (mul_le_of_le_one_left (sub_nonneg.mpr h5) (hwb h1)).trans h6
    have ha : |exp (-x)*exp (-t)-exp (-(f x))*v x|≤t+2*t*M*(1+M)+2*t*(1+2*M) := by
      rw [abs_le] at hdiff ⊢
      constructor <;> nlinarith only [hdiff.1,hdiff.2,he,he',h3,
        mul_nonneg (exp_pos (-x)).le (sub_nonneg.mpr htw),
        mul_nonneg (exp_pos (-(f x))).le (sub_nonneg.mpr h5),ht,
        mul_nonneg (by positivity : 0≤2*t*M) (by linarith : 0≤1+M),
        mul_nonneg (by positivity : 0≤2*t) (by linarith : 0≤1+2*M)]
    change |exp (-x)*(exp (-t)*B (f x))-(exp (-(f x))*B (f x))*v x|≤_
    rw [show exp (-x)*(exp (-t)*B (f x))-(exp (-(f x))*B (f x))*v x=
        (exp (-x)*exp (-t)-exp (-(f x))*v x)*B (f x) by ring,abs_mul]
    exact (mul_le_mul ha (hb _ (mapin x hx)) (abs_nonneg _) (by positivity)).trans_eq (by dsimp [δ];ring)
  have hall := V0106MovingBracket.transport hM htM.2.1 hMM.2.1 (monotone ht (by norm_num) hM)
    hWi hRi hG hbG hf hd hp hΔ
  have he : S*((10-f 10)+(M-f M))≤S*(4*t*M*(1+M)) :=
    mul_le_mul_of_nonneg_left (by linarith only [htM.2.2.1,hMM.2.2.1]) hS
  have hfin : |(∫x in (10:ℝ)..M,W x)-(∫x in (10:ℝ)..M,G x)|≤t*S*coeff M := by
    calc
      _ ≤ δ*(M-10)+S*((10-f 10)+(M-f M)) := hall
      _ ≤ δ*(M-10)+S*(4*t*M*(1+M)) := by linarith only [he]
      _ = t*S*coeff M := by dsimp only [δ,coeff];ring
  exact hfin
end
end ColdStartV13.V0106RefreshWeight
#assert_standard_axioms ColdStartV13.V0106RefreshWeight.actual
