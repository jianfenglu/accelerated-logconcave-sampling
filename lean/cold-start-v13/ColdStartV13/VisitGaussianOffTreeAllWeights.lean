import ColdStartV13.VisitGaussianOffTreeReadRates
import ColdStartV13.VisitGaussianOffTreeClockRenderer

open private ColdStartV13.VisitCoefficients.thetaW_bound ColdStartV13.VisitCoefficients.tensor_le
  from ColdStartV13.VisitCoefficients
namespace ColdStartV13.VisitGaussianOffTreeAllWeights
open Set Finset
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitClockMarkPolynomial
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.VisitCoefficients
open ColdStartV13.VisitGaussianOffTreeClockRenderer (rate)
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.LocalResidualNodes
noncomputable section
variable {d:ℕ}

theorem grid_size (C:Data d):
    let D:=base C
    let M:ℝ:=↑(2^C.p:ℕ)
    2≤D ∧ 1≤M ∧ M^4≤D ∧ (Fintype.card (Cube C.p):ℝ)≤D^15:=by
  intro D M
  have h90:90≤C.A:=by have:=C.hA;omega
  obtain ⟨_,hq,hq2,_,_,_,_⟩:=scheduled_row_inputs h90 C.k16 rfl C.cut
  change 0<C.q at hq
  change C.q≤1/2 at hq2
  have hD₂:2≤D:=by
    change 2≤(2:ℝ)^C.L
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) C.pars.2.2
  have hqD:C.q⁻¹≤D:=by
    have hε:C.q^(C.k/4)=D⁻¹:=Precision.ε₀_dyadic C.k16 rfl
    have h:C.q≤1:=hq2.trans (by norm_num)
    have hs:D⁻¹≤C.q:=by
      rw [←hε]
      simpa using pow_le_pow_of_le_one hq.le h (show 1≤C.k/4 by have:=C.k16;omega)
    simpa using (inv_le_inv₀ hq (inv_pos.mpr ((by norm_num:(0:ℝ)<2).trans_le hD₂))).2 hs
  have hM:1≤M:=by dsimp only [M];exact_mod_cast Nat.one_le_pow C.p 2 (by decide)
  have hqM:M^4≤C.q⁻¹:=by
    have hnz:(2^C.p:ℕ)^4=Precision.n C.A C.k:=by
      unfold Data.p Precision.n
      rw [Precision.M₀_dyadic (show C.k=2^C.s from rfl)]
    have hn:(Precision.n C.A C.k:ℝ)=M^4:=by dsimp only [M];exact_mod_cast hnz.symm
    change M^4≤(((Precision.n C.A C.k:ℝ)^C.k)⁻¹)⁻¹
    rw [inv_inv,hn]
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_pow₀ hM) (show 1≤C.k by have:=C.k16;omega)
  have hcard:(Fintype.card (Cube C.p):ℝ)≤8*M^4:=by
    dsimp only [M]
    exact_mod_cast card_cube_le C.p
  have hcard':(Fintype.card (Cube C.p):ℝ)≤D^15:=calc
    _≤8*M^4:=hcard
    _≤8*D:=mul_le_mul_of_nonneg_left (hqM.trans hqD) (by norm_num)
    _≤D^3*D:=mul_le_mul_of_nonneg_right
      (by simpa only [show (2:ℝ)^3=8 by norm_num] using pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2) hD₂ 3)
      (by linarith only [hD₂])
    _=D^4:=by ring
    _≤D^15:=pow_le_pow_right₀ (by linarith only [hD₂]) (by decide)
  exact ⟨hD₂,hM,hqM.trans hqD,hcard'⟩

theorem horizontal (C:Data d) {r R δ:ℝ} (h:Valid C r R δ) {u v c:ℝ}
    (hu:u∈Icc (0:ℝ) 1) (hv:v∈Icc (0:ℝ) 1) (hc:c∈Icc (0:ℝ) 1):
    (∑j:Cube C.p,|thetaW C.p r δ R C.L u v c j|)≤(base C)^47:=by
  let D:=base C
  let M:ℝ:=↑(2^C.p:ℕ)
  let ψ:=R^2/(C.L:ℝ)
  obtain ⟨hr,hR,hD₂,_,hL,_,hδ,hψ,_,hα,_,_⟩:=VisitGaussianOffTreeFitScale.budget C
    h.radius h.radius_hi h.speed h.scale h.ratio h.ratio_hi
  obtain ⟨_,hM,_,hCard⟩:=grid_size C
  have hD1:1≤D:=(by norm_num:(1:ℝ)≤2).trans hD₂
  have hδ0:0≤δ:=(by norm_num:(0:ℝ)≤1/2).trans h.speed
  have hLn:0<(C.L:ℝ):=by exact_mod_cast (zero_lt_one.trans_le C.pars.2.2)
  have hψ0:0<ψ:=div_pos (sq_pos_of_pos hR) hLn
  have hs:1≤Real.sqrt M:=Real.one_le_sqrt.mpr hM
  have hθ:=ColdStartV13.VisitCoefficients.thetaW_bound hr.le hδ0 hR hLn hα hu hv hc
  have h1:r*(24*C.L/Real.sqrt M)≤24*D:=by
    have h1:24*C.L/Real.sqrt M≤24*C.L:=div_le_self (by positivity) hs
    exact (((mul_le_mul_of_nonneg_left h1 hr.le).trans
      (mul_le_of_le_one_left (by positivity) h.radius_hi)).trans (mul_le_mul_of_nonneg_left hL (by norm_num)))
  have h2:δ/ψ≤D^25:=by rw [div_eq_mul_inv];exact
    (mul_le_mul hδ hψ (by positivity) (by positivity)).trans_eq (by ring)
  have h3:16*C.L/Real.sqrt M≤16*D:=(div_le_self (by positivity) hs).trans
    (mul_le_mul_of_nonneg_left hL (by norm_num))
  have hθ':normRow (thetaW C.p r δ R C.L u v c)≤24*D+16*D^26:=
    hθ.trans (add_le_add h1 ((mul_le_mul h2 h3 (by positivity) (by positivity)).trans_eq (by ring)))
  have hD26:D≤D^26:=by simpa only [pow_one] using pow_le_pow_right₀ hD1 (by decide:1≤26)
  have h40:40≤D^6:=(by norm_num:(40:ℝ)≤2^6).trans
    (pow_le_pow_left₀ (by norm_num) hD₂ _)
  have hθ32:normRow (thetaW C.p r δ R C.L u v c)≤D^32:=calc
    _≤24*D+16*D^26:=hθ'
    _≤40*D^26:=by linarith only [hD26]
    _≤D^6*D^26:=mul_le_mul_of_nonneg_right h40 (by positivity)
    _=_:=by ring
  calc _≤∑_j:Cube C.p,D^32:=sum_le_sum (fun j _=>(abs_coordinate_le_row _ j).trans hθ32)
       _=(Fintype.card (Cube C.p):ℝ)*D^32:=by simp
       _≤D^15*D^32:=mul_le_mul_of_nonneg_right hCard (by positivity)
       _=_:=by ring

theorem derivative (C:Data d) {r R δ:ℝ} (h:Valid C r R δ) {u:ℝ} (hu:u∈Icc (0:ℝ) 1)
    (b term:Bool):(∑j:Cube C.p,|rate C.p r R C.L δ u b term j|)≤(base C)^48:=by
  let D:=base C
  let M:ℝ:=↑(2^C.p:ℕ)
  let ψ:=R^2/(C.L:ℝ)
  obtain ⟨hr,hR,hD₂,_,hL,_,hδ,hψ,_,hα,_,_⟩:=VisitGaussianOffTreeFitScale.budget C
    h.radius h.radius_hi h.speed h.scale h.ratio h.ratio_hi
  obtain ⟨_,hM,hM4,hCard⟩:=grid_size C
  have hD1:1≤D:=(by norm_num:(1:ℝ)≤2).trans hD₂
  have hδ0:0<δ:=(by norm_num:(0:ℝ)<1/2).trans_le h.speed
  have hLn:0<(C.L:ℝ):=by exact_mod_cast (zero_lt_one.trans_le C.pars.2.2)
  have hm4:M≤M^4:=by simpa only [pow_one] using pow_le_pow_right₀ hM (by decide:1≤4)
  have hmD:M≤D:=hm4.trans hM4
  cases b
  · let q:=Real.sqrt R
    let r₀:=r/(2*δ)
    have hq:q^2=R:=Real.sq_sqrt hR.le
    have hq0:0<q:=Real.sqrt_pos.mpr hR
    have hr₀:0≤r₀:=by dsimp [r₀];positivity
    have hr₁:r₀≤1:=(div_le_one (by positivity)).2 (h.radius_hi.trans (by linarith only [h.speed]))
    have hαq:((2^C.p:ℕ):ℝ)*alpha C.p (q^2)≤C.L:=by rw [hq];exact hα
    have Hq:=wClockRate_l1_le term C.p hq0 hLn.le hr₀ hr₁ hαq hu
    have HR2:C.L^2*M/q^4=(C.L*M)*ψ⁻¹:=by
      rw [show q^4=R^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,hq]]
      dsimp [ψ]
      field_simp
    have Hb:(∑j:Cube C.p,|wClockRate term C.p q C.L r₀ u j|)≤D^27:=by
      have L₀:16*C.L*M^4≤16*D^2:=by
        rw [mul_assoc,pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hL hM4 (by positivity) (by positivity)) (by norm_num)
      have L₁:8*C.L^2*M/q^4≤8*D^7:=by
        rw [show 8*C.L^2*M/q^4=8*(C.L^2*M/q^4) by ring,HR2]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul
          (mul_le_mul hL hmD (by positivity) (by positivity)) hψ (by positivity) (by positivity)).trans_eq (by ring))
          (by norm_num)
      have h2:D^2≤D^7:=pow_le_pow_right₀ hD1 (by decide)
      have h24:24≤D^5:=(by norm_num:(24:ℝ)≤2^5).trans
        (pow_le_pow_left₀ (by norm_num) hD₂ _)
      have hs:16*D^2+8*D^7≤D^12:=calc
        _≤24*D^7:=by linarith only [h2]
        _≤D^5*D^7:=mul_le_mul_of_nonneg_right h24 (by positivity)
        _=_:=by ring
      exact Hq.trans ((mul_le_mul hCard ((add_le_add L₀ L₁).trans hs)
        (by positivity) (by positivity)).trans_eq (by ring))
    have eq(j:Cube C.p):rate C.p r R C.L δ u false term j=
        (2*δ)*wClockRate term C.p q C.L r₀ u j:=by
      simp only [rate,wClockRate,Bool.false_eq_true,ite_false,hq,r₀]
      cases term <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;>
        field_simp [hR.ne',hδ0.ne',hLn.ne']
      all_goals ring
    have scaled(j:Cube C.p):|rate C.p r R C.L δ u false term j|=
        (2*δ)*|wClockRate term C.p q C.L r₀ u j|:=by
      rw [eq,abs_mul,abs_of_nonneg (show 0≤2*δ by positivity)]
    simp_rw [scaled]
    rw [←Finset.mul_sum]
    have hδ':2*δ≤D^21:=calc
      _≤D*D^20:=mul_le_mul hD₂ hδ hδ0.le (by positivity)
      _=_:=by ring
    exact (mul_le_mul hδ' Hb (sum_nonneg fun _ _=>abs_nonneg _) (by positivity)).trans_eq (by ring)
  · have h0:(0:ℝ)∈Set.Icc (0:ℝ) 1:=by norm_num
    have h1:(1:ℝ)∈Set.Icc (0:ℝ) 1:=by norm_num
    have hm:(1/2:ℝ)∈Set.Icc (0:ℝ) 1:=by norm_num
    have ht:=value_bound ((2^C.p)^2) (by positivity) hu
    have h0':=value_bound (2^C.p) (by positivity) h0
    have h1':=value_bound (2^C.p) (by positivity) h1
    have hm':=value_bound (2^C.p) (by positivity) hm
    have hG:normRow (gRate C.p u)≤16:=by
      unfold gRate
      exact (normRow_sub _ _).trans ((add_le_add
        (ColdStartV13.VisitCoefficients.tensor_le _ ht h0' hm')
        (ColdStartV13.VisitCoefficients.tensor_le _ ht h1' hm')).trans_eq (by norm_num))
    have H:(∑j:Cube C.p,|gRate C.p u j|)≤(Fintype.card (Cube C.p):ℝ)*16:=
      (sum_le_sum (fun j _=>(abs_coordinate_le_row _ j).trans hG)).trans_eq (by simp)
    simp_rw [rate,ite_true,abs_mul,abs_of_pos hδ0]
    rw [←Finset.mul_sum]
    have h16:16≤D^4:=by
      simpa only [show (2:ℝ)^4=16 by norm_num] using pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2) hD₂ 4
    calc _≤D^20*(D^15*D^4):=mul_le_mul hδ (H.trans (mul_le_mul hCard h16 (by norm_num) (by positivity)))
           (sum_nonneg fun _ _=>abs_nonneg _) (by positivity)
         _=D^39:=by ring
         _≤D^48:=pow_le_pow_right₀ hD1 (by decide)
end
end ColdStartV13.VisitGaussianOffTreeAllWeights

#print axioms ColdStartV13.VisitGaussianOffTreeAllWeights.horizontal
#print axioms ColdStartV13.VisitGaussianOffTreeAllWeights.derivative
