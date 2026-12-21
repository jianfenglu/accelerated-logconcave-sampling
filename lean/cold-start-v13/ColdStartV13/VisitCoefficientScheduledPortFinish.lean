
import ColdStartV13.VisitCoefficientArbitraryOrbit
import ColdStartV13.VisitCoefficientSignedDyadic
namespace ColdStartV13.VisitCoefficientScheduledPortFinish
open Set Real MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.Quadrature ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitGrid ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitShift ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitCoefficientToleranceDyadic
open ColdStartV13.VisitCoefficientNativePortPipeline ColdStartV13.VisitCoefficientLocalNativeLagThreshold
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalZeroVelocity
open ColdStartV13.VisitCoefficientLocalZeroFibre ColdStartV13.VisitCoefficientGaussianNodeTransfer
open ColdStartV13.VisitCoefficientLocalCPrecision ColdStartV13.VisitGaussianInitialMismatch
open ColdStartV13.VisitFreshScoreTolerance ColdStartV13.VisitFreshScoreThreshold
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)

theorem accuracy (C:Data d) (r T:ℝ) (hr:0≤r):
    T≤τ C r T:=by
  have hp (j:ℕ):0≤VisitFreshMomentPrices.price d j:=by
    unfold VisitFreshMomentPrices.price
    have hh:0≤VisitFreshMomentPrices.moment j:=integral_nonneg (fun x=>pow_nonneg (abs_nonneg x) _)
    positivity
  have ha:=C.pars.1.le
  have hq:=C.frame.q_pos.le
  have hP:=hp 2
  have hQ:=hp 14
  dsimp only [τ,threshold,level]
  have hC:0≤38*(1+(2*VisitFreshMomentPrices.price d 2+4))+
      4*(Module.finrank ℝ E:ℝ)*(18*(14680064*C.q⁻¹^9*C.a)*r⁻¹):=by positivity
  have hN:0≤192*(3*(Module.finrank ℝ E:ℝ))^2*(1+sqrt (exp 2)):=by positivity
  linarith only [hP,hQ,hC,hN,
      show 0≤(38*(1+(2*VisitFreshMomentPrices.price d 2+4))+
                4*(Module.finrank ℝ E:ℝ)*(18*(14680064*C.q⁻¹^9*C.a)*r⁻¹))*(16+12*(2*VisitFreshMomentPrices.price d 2)) by positivity,
      show 0≤4*(16*(18*(14680064*C.q⁻¹^9*C.a)*r⁻¹)*(1+(2*VisitFreshMomentPrices.price d 2+4))+
        (36+2*(Module.finrank ℝ E:ℝ)*(2*(162*(14680064*C.q⁻¹^9*C.a)*(r⁻¹)^2)+4*(18*(14680064*C.q⁻¹^9*C.a)*r⁻¹)^2)))^2*
          (2*VisitFreshMomentPrices.price d 2) by positivity]

theorem dyadic_energy {D:ℝ} (hD:2≤D) (a b k:ℕ) (h:a+k+5≤b):
    2*((D⁻¹^b+(D⁻¹^b+D⁻¹^b)/3)^2+2*(D⁻¹^b+(D⁻¹^b+D⁻¹^b)/3)*D^k)≤D⁻¹^a := by
  have d:0<D:=lt_of_lt_of_le (by norm_num) hD
  have hi:0≤D⁻¹:=inv_nonneg.mpr d.le
  have hI:D⁻¹≤1:=inv_le_one_of_one_le₀ ((by norm_num: (1:ℝ)≤2).trans hD)
  let e:=D⁻¹^b
  have e0:0≤e:=pow_nonneg hi _
  have e1:e≤1:=pow_le_one₀ hi hI
  have k1:1≤D^k:=one_le_pow₀ ((by norm_num: (1:ℝ)≤2).trans hD)
  have F:2*((e+(e+e)/3)^2+2*(e+(e+e)/3)*D^k)≤16*(e*D^k):=by
    have es:e^2≤e*D^k:=by simpa only [pow_two] using mul_le_mul_of_nonneg_left (e1.trans k1) e0
    nlinarith only [es,mul_nonneg e0 (pow_nonneg d.le k)]
  apply F.trans
  have hN:e≤D⁻¹^(a+k+5):=pow_le_pow_of_le_one hi hI h
  have hp:16*D⁻¹^5≤1:=by
    have ht:D⁻¹≤(2:ℝ)⁻¹:=(inv_le_inv₀ d (by norm_num)).2 hD
    have hT:=pow_le_pow_left₀ hi ht 5
    have hh:D⁻¹^5≤1/32:=hT.trans_eq (by norm_num)
    linarith only [hh]
  calc 16*(e*D^k)≤16*(D⁻¹^(a+k+5)*D^k):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN (pow_nonneg d.le _)) (by norm_num)
    _=(16*D⁻¹^5)*D⁻¹^a:=by rw [pow_add,pow_add,inv_pow D k];field_simp
    _≤_:=mul_le_of_le_one_left (pow_nonneg hi _) hp

theorem dyadic_lag {D τ r:ℝ} (hD:2≤D) (hτ:0<τ) (hr:0<r) (hR:r⁻¹≤D^4)
    (a:ℕ) (hT:D^(a+8)≤τ):(r⁻¹)^2*τ⁻¹≤D⁻¹^a := by
  have d:0<D:=lt_of_lt_of_le (by norm_num) hD
  calc (r⁻¹)^2*τ⁻¹≤(D^4)^2*(D^(a+8))⁻¹ :=
      mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hR 2) ((inv_le_inv₀ hτ (pow_pos d _)).2 hT)
        (inv_nonneg.mpr hτ.le) (sq_nonneg _)
     _=D⁻¹^a:=by rw [←pow_mul,pow_add,inv_pow]; field_simp

theorem actual (a₀:ℕ):
    ∃B:ℕ,∀{d:ℕ} (C:Data d) (u:C.ClockChoice) (i:Root C.p) (a:Prefix C.p C.H) (term:Bool),
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let r:=radius C.q i.val (List.ofFn a.2)
    let t:ℝ:=u i a
    let Γ:=(stdGaussian (V (Fin d))).prod (stdGaussian (V (Fin d)))
    let e:=(base C)⁻¹^B
    ∀A φ Ψ,Genuine C r A φ Ψ →
      (∀x (j:Cube C.p),let v:=node ((2^C.p)^2) j.1;let b:=node (2^C.p) j.2.1;let c:=node (2^C.p) j.2.2
         MemLp (werr C r x (Ψ x) A v b c) 2 Γ ∧ rms Γ (werr C r x (Ψ x) A v b c)≤e)→
      (∀x j,MemLp (gerr C r x (Ψ x) A j) 2 Γ ∧ rms Γ (gerr C r x (Ψ x) A j)≤e)→
      (∀x dot b,let D:=Raw C r x (Ψ x) A t dot b term (φ x) (velocity C x hr.1 hr.2)
        MemLp D 2 Γ ∧ rms Γ D≤e)→
      ∀x,(∫⁻ w,∫⁻ g,ENNReal.ofReal (∑j,(gaussianE C u i a term .lag x w g j)^2) ∂stdGaussian (V (Fin d)) ∂stdGaussian (V (Fin d)))≤
          ENNReal.ofReal ((base C)⁻¹^a₀) ∧
        VisitCoefficientLocalVelocityPrice.fibre C u i a term x≤ENNReal.ofReal ((base C)⁻¹^a₀):=by
  obtain ⟨B₀,HB⟩:=scheduled (a₀+8)
  obtain ⟨k,Hk⟩:=VisitCoefficientSignedDyadic.multiplier
  let B:=max (B₀+5) (a₀+k+5)
  refine ⟨B,?_⟩
  intro d C u i a term hr r t Γ e A φ Ψ HG W G H
  have HP:=VisitCoefficientArbitraryOrbit.given C u i a term A φ Ψ HG
  let D:=base C
  let T:=D^(a₀+8)
  let z:Row:=⟨d,C,i,a,T⟩
  have hD:2≤D:=(list_budget C i a).1
  have dp:0<D:=lt_of_lt_of_le (by norm_num) hD
  have rB:r⁻¹≤D^4:=(list_budget C i a).2.2.2.2.1
  have hT:0≤T:=pow_nonneg dp.le _
  have hτ:0<τ C r T:=(tau_pos z hT).2
  have hτb:D⁻¹^B₀≤(τ C r T)⁻¹^322/4:=(HB z hT le_rfl).2
  have e0:0≤e:=pow_nonneg (inv_nonneg.mpr dp.le) _
  have hEb:2*(e+(e+e)/3)^2≤D⁻¹^B₀:=by
    have h:=dyadic_energy hD B₀ B 0 (by simpa only [add_zero] using le_max_left (B₀+5) (a₀+k+5))
    have heM:0≤2*(e+(e+e)/3)*D^0:=by positivity
    linarith only [show 2*((e+(e+e)/3)^2+2*(e+(e+e)/3)*D^0)≤D⁻¹^B₀ from h,heM]
  have hP:=HP e e e T (D^k) e0 e0 hT (pow_nonneg dp.le _) (Hk C i a) (hEb.trans hτb) W G H
  intro x
  refine ⟨(hP x).1.trans (ENNReal.ofReal_le_ofReal ?_),(hP x).2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact dyadic_lag hD hτ hr.1 rB a₀ (accuracy C r T hr.1.le)
  · exact dyadic_energy hD a₀ B k (le_max_right _ _)
end
end ColdStartV13.VisitCoefficientScheduledPortFinish
#print axioms ColdStartV13.VisitCoefficientScheduledPortFinish.actual

