import ColdStartV13.VisitGaussianPostfitSameTable

namespace ColdStartV13.VisitGaussianOffTreeFitScale
open Set Finset
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.VisitCoefficients ColdStartV13.VisitClockMarkPolynomial
noncomputable section
variable {d:ℕ}

/-- The size data for an actual reference-table visit, not restricted to
the on-tree specialization R=q² and δ=1/2. Inputs are precisely
VisitValidity.Made.sizes; the output includes the true row contraction. -/
theorem budget (C:Data d) {r R δ:ℝ} (hr:C.q^C.k≤r) (hr1:r≤1)
    (hδ:1/2≤δ) (hτ:r*δ≤(C.q^16)⁻¹) (hR:C.q^2≤R) (hR1:R≤1/2):
    let D:=base C
    let N:=(Fintype.card (Cube C.p):ℝ)*(112*(r*δ)/(R^2*C.L))
    0<r ∧ 0<R ∧ 2≤D ∧ (d:ℝ)≤D ∧ (C.L:ℝ)≤D ∧ r⁻¹≤D^4 ∧
    δ≤D^20 ∧ (R^2/(C.L:ℝ))⁻¹≤D^5 ∧
    |δ| *C.a*r≤(R/2)^2 ∧
    (↑(2^C.p:ℕ):ℝ)*alpha C.p R≤C.L ∧
    (∀j:Cube C.p,(∑k,|coefficient C.p r δ R C.L j k|)≤N) ∧ C.a*N≤1/4:=by
  intro D N
  have h90:90≤C.A:=by have:=C.hA;omega
  obtain ⟨_,hq,hq2,hL,_,_,_⟩:=scheduled_row_inputs h90 C.k16 rfl C.cut
  change 0<C.q at hq
  change C.q≤1/2 at hq2
  have hq1:C.q≤1:=hq2.trans (by norm_num)
  have hr0:0<r:=(pow_pos hq _).trans_le hr
  have hR0:0<R:=(sq_pos_of_pos hq).trans_le hR
  have hδ0:0≤δ:=(by norm_num:(0:ℝ)≤1/2).trans hδ
  have hL0:1≤(C.L:ℝ):=(by norm_num:(1:ℝ)≤2).trans hL
  have hD₂:2≤D:=by
    change 2≤(2:ℝ)^C.L
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) C.pars.2.2
  have hD:0<D:=lt_of_lt_of_le (by norm_num) hD₂
  have hLD:(C.L:ℝ)≤D:=by
    change (C.L:ℝ)≤(2:ℝ)^C.L
    exact_mod_cast (Nat.lt_two_pow_self (n:=C.L)).le
  have hε:C.q^(C.k/4)=D⁻¹:=Precision.ε₀_dyadic C.k16 rfl
  have hiq:C.q⁻¹≤D:=by
    have hsmall:D⁻¹≤C.q:=by
      rw [←hε]
      simpa using pow_le_pow_of_le_one hq.le hq1 (show 1≤C.k/4 by have:=C.k16;omega)
    simpa using (inv_le_inv₀ hq (inv_pos.mpr hD)).2 hsmall
  have h4:C.k/4*4=C.k:=Nat.div_mul_cancel (Precision.four_dvd C.k16 rfl)
  have hir:r⁻¹≤D^4:=by
    have hsmall:D⁻¹^4≤r:=by rw [←hε,←pow_mul,h4];exact hr
    simpa only [←inv_pow,inv_inv] using
      (inv_le_inv₀ hr0 (show 0<D⁻¹^4 by positivity)).2 hsmall
  have hτD:r*δ≤D^16:=hτ.trans (by
    rw [←inv_pow];exact pow_le_pow_left₀ (inv_nonneg.mpr hq.le) hiq _)
  have hd:δ≤D^20:=calc
    _=r⁻¹*(r*δ):=by field_simp
    _≤D^4*D^16:=mul_le_mul hir hτD (mul_nonneg hr0.le hδ0) (by positivity)
    _=_:=by ring
  have hR4:C.q^4≤R^2:=by
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg C.q) hR _
  have hiR:(R^2)⁻¹≤(C.q⁻¹)^4:=by
    rw [inv_pow]
    exact (inv_le_inv₀ (sq_pos_of_pos hR0) (pow_pos hq 4)).2 hR4
  have hψ:(R^2/(C.L:ℝ))⁻¹≤D^5:=calc
    _=C.L*(R^2)⁻¹:=by rw [inv_div,div_eq_mul_inv]
    _≤D*(C.q⁻¹)^4:=mul_le_mul hLD hiR (by positivity) hD.le
    _≤D*D^4:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hiq _) hD.le
    _=_:=by ring
  have hAτ:C.a*(r*δ)≤C.q^17:=calc
    _≤C.q^33*(C.q^16)⁻¹:=mul_le_mul
      (pow_le_pow_of_le_one hq.le hq1 (show 33≤C.A by omega)) hτ
      (mul_nonneg hr0.le hδ0) (by positivity)
    _=C.q^17:=by rw [show (33:ℕ)=17+16 by decide,pow_add];field_simp
  have hGrade:|δ| *C.a*r≤(R/2)^2:=by
    rw [abs_of_nonneg hδ0,show δ*C.a*r=C.a*(r*δ) by ring]
    have hq':C.q^2≤(1/2:ℝ)^2:=pow_le_pow_left₀ hq.le hq2 _
    calc _≤C.q^17:=hAτ
         _≤C.q^6:=pow_le_pow_of_le_one hq.le hq1 (by decide)
         _=C.q^4*C.q^2:=by ring
         _≤C.q^4*(1/2:ℝ)^2:=mul_le_mul_of_nonneg_left hq' (by positivity)
         _≤(R/2)^2:=by rw [div_pow];nlinarith only [hR4]
  obtain ⟨hα,hM⟩:=scheduled_precision (fixed_parameters h90 C.k16 rfl C.cut) (by omega) hR hR1
  have hentry(j k:Cube C.p):|coefficient C.p r δ R C.L j k|≤112*(r*δ)/(R^2*C.L):=
    (abs_coordinate_le_row _ k).trans (coefficient_bound hr0.le hr1 hδ hR0 hR1 hL hα hM j)
  have hN:∀j:Cube C.p,(∑k,|coefficient C.p r δ R C.L j k|)≤N:=fun j=>
    (sum_le_sum (fun k _=>hentry j k)).trans_eq (by simp [N])
  have hDen:C.q^4≤R^2*(C.L:ℝ):=hR4.trans (le_mul_of_one_le_right (sq_nonneg R) hL0)
  have hN' : N≤(r*δ)*rowBound C.p C.q:=by
    dsimp only [N]
    unfold rowBound
    rw [show r*δ*((Fintype.card (Cube C.p):ℝ)*(112/C.q^4))=
        (Fintype.card (Cube C.p):ℝ)*((112*(r*δ))/C.q^4) by ring]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hq 4) hDen) (Nat.cast_nonneg _)
  have hRw:= (actual_velocity_prefactors h90 C.k16 rfl C.cut).2.2
  have hC : C.a*N≤1/4:=calc
    _≤C.a*((r*δ)*rowBound C.p C.q):=mul_le_mul_of_nonneg_left hN' C.pars.1.le
    _=(C.a*(r*δ))*rowBound C.p C.q:=by ring
    _≤C.q^17*(896*(C.q⁻¹)^5):=mul_le_mul hAτ hRw (by unfold rowBound;positivity) (by positivity)
    _=896*C.q^12:=by rw [inv_pow];rw [show (17:ℕ)=12+5 by decide,pow_add];field_simp
    _≤896*(1/2:ℝ)^12:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hq2 _) (by norm_num)
    _≤1/4:=by norm_num
  exact ⟨hr0,hR0,hD₂,VisitCoefficientLocalGPrecision.dimension C,hLD,hir,hd,hψ,hGrade,hα,hN,hC⟩
end
end ColdStartV13.VisitGaussianOffTreeFitScale

#print axioms ColdStartV13.VisitGaussianOffTreeFitScale.budget
