import ColdStartV13.VisitCoefficientLocalZeroResidual
import ColdStartV13.VisitCoefficientAllClockRows
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! §6.5 local leading clock identity. Differentiate the same fitted C,G
and exact nodal residual on a frozen physical tape. -/
namespace ColdStartV13.VisitImpulseLocalLeadingClock
open Set Finset MeasureTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GainSkewScalar
open ColdStartV13.VisitGrid ColdStartV13.LocalZeroGainBlock ColdStartV13.VisitCoefficients
open ColdStartV13.LocalResidualNodes ColdStartV13.VisitLocalPositionClockEnergy
open ColdStartV13.VisitFreshFittedClock ColdStartV13.QuadratureTail
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitShift
open scoped ContDiff
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

def row (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (j:Cube C.p) (z:Z):E:=
  actualForce C.frame hr hr1 (x,z) j

def wgt (C:Data d) (dot:Bool) (u:ℝ) (j:Cube C.p):ℝ:=
  VisitCoefficientAllClockRows.coeff C.p C.q C.L 1 u dot true true j

def out (C:Data d) (r:ℝ) (x:E):E→E:=
  axisForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) r x (endpoint (C.q^2))

def q0 (C:Data d) (r:ℝ) (x:E):E:=
  meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) r x

def clockRow (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (b:Bool) (u:ℝ) (z:Z):E:=
  clock b true C.frame hr hr1 x u z

def dotRow (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (b:Bool) (u:ℝ) (z:Z):E:=
  deriv (fun t=>clockRow C hr hr1 x b t z) u

def delta (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (b:Bool) (u:ℝ) (z v:Z):E:=
  dotRow C hr hr1 x b u z-fderiv ℝ (clockRow C hr hr1 x b u) z v

theorem force_eq (C:Data d):
    C.frame.force=meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a):=by
  have hA:90≤C.A:=by have:=C.hA;omega
  unfold Data.frame ScheduledComparisonLaw.posteriorFrame scheduledFrame
  generalize scheduled_row_inputs hA C.k16 rfl C.cut=hD
  rcases hD with ⟨_,_,_,_,_,_,_⟩
  rfl

theorem force_c1 (C:Data d) (s:ℝ) (hs:0<s):ContDiff ℝ 1 (C.frame.force s):=by
  rw [force_eq]
  exact ClockTableHessian.actual_physical_force_smooth C.hk C.pars.1
    C.hU C.hsc C.hlip C.x₀ C.hmode s hs 1

theorem smooth_out (C:Data d) {r:ℝ} (hr:0<r) (x:E):ContDiff ℝ 1 (out C r x):=by
  have hq:0<C.q:=C.frame.q_pos
  have hqq:=C.frame.q_ceil
  have haux:0≤1-(C.q^2)^2:=by nlinarith [sq_nonneg C.q,mul_self_le_mul_self (sq_nonneg C.q) hqq]
  have hs:sqrt (1-(endpoint (C.q^2))^2)=C.q^2:=by
    rw [endpoint,sq_sqrt haux,sub_sub_cancel,sqrt_sq (sq_nonneg C.q)]
  unfold out axisForce
  rw [hs,←force_eq C]
  have ha:ContDiff ℝ 1 (fun y:E=>x+(r*endpoint (C.q^2)) • y):=by fun_prop
  exact (force_c1 C (r*C.q^2) (by positivity)).comp ha

theorem row_smooth (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (j:Cube C.p):
    ContDiff ℝ 1 (row C hr hr1 x j):=
  (actualForce_contDiff C.frame hr hr1 (fun s hs _=>force_c1 C s hs) one_ne_zero j).comp
    (contDiff_const.prodMk contDiff_id)

theorem dot_spare (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (u:ℝ) (z:Z):
    dotRow C hr hr1 x true u z=∑j,wgt C true u j • row C hr hr1 x j z:=by
  have h:=VisitCoefficientAllClockRows.native_eq C.frame hr hr1 x u true true true z
  change deriv (fun t=>clockRow C hr hr1 x true t z) u=0+
    ∑j,VisitCoefficientAllClockRows.coeff C.p C.q C.L r u true true true j • row C hr hr1 x j z at h
  simpa only [dotRow,wgt,VisitCoefficientAllClockRows.coeff,ite_true,zero_add] using h

theorem value_spare (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (u:ℝ) (z:Z):
    clockRow C hr hr1 x true u z=z.2+∑j,wgt C false u j • row C hr hr1 x j z:=
  VisitCoefficientAllClockRows.native_eq C.frame hr hr1 x u false true true z

private theorem value_cont (n:ℕ) (j:Index n):Continuous (fun t=>value n t j):=by
  unfold value readRow datumWeight
  exact continuous_finsetSum _ (fun k _=>
    ((show Differentiable ℝ (mode k) from fun t=>(mode_hasDerivAt k t).differentiableAt).continuous).mul_const _)

private theorem unit_read_deriv (n:ℕ) (u:ℝ) (j:Index n):
    HasDerivAt (fun t=>integ n (fun _=>1) t j) (value n u j) u:=by
  unfold integ value readRow datumWeight
  apply HasDerivAt.fun_sum
  intro k _
  have hc:Continuous (mode k):=
    (show Differentiable ℝ (mode k) from fun t=>(mode_hasDerivAt k t).differentiableAt).continuous
  have hk:=intervalIntegral.integral_hasDerivAt_right (a:=0)
    (hc.intervalIntegrable (0:ℝ) u) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  apply HasDerivAt.mul_const
  simpa only [moments,one_mul] using hk

theorem wgt_dot (C:Data d) (u:ℝ) (j:Cube C.p):
    HasDerivAt (fun t=>wgt C false t j) (wgt C true u j) u:=by
  let m:ℕ:=2^C.p
  let a:=value m 0 j.2.1
  let b:=value m 1 j.2.1
  let c:=value m (1/2) j.2.2
  have h₁:=((unit_read_deriv (m^2) u j.1).mul_const a).mul_const c
  have h₂:=((unit_read_deriv (m^2) u j.1).mul_const b).mul_const c
  exact (h₁.sub h₂).const_mul (1/2:ℝ)

theorem wgt_cont (C:Data d) (j:Cube C.p):Continuous (fun u=>wgt C true u j):=by
  change Continuous (fun u=>(1/2:ℝ)*gRate C.p u j)
  unfold gRate tensor
  exact ((((value_cont _ _).mul_const _).mul_const _).sub
    (((value_cont _ _).mul_const _).mul_const _)).const_mul _

theorem value_space (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (u:ℝ) (z v:Z):
    fderiv ℝ (clockRow C hr hr1 x true u) z v=
      v.2+∑j,wgt C false u j • fderiv ℝ (row C hr hr1 x j) z v:=by
  simp_rw [show clockRow C hr hr1 x true u=
    fun z=>z.2+∑j,wgt C false u j • row C hr hr1 x j z from funext (value_spare C hr hr1 x u)]
  have h:HasFDerivAt (Prod.snd:Z→E) (ContinuousLinearMap.snd ℝ E E) z:=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
  have H:HasFDerivAt (fun y:Z=>y.2+∑j,wgt C false u j • row C hr hr1 x j y)
      ((ContinuousLinearMap.snd ℝ E E)+∑j,wgt C false u j • fderiv ℝ (row C hr hr1 x j) z) z:=
    h.add (HasFDerivAt.fun_sum fun j _ =>(((row_smooth C hr hr1 x j).differentiable one_ne_zero) z).hasFDerivAt.const_smul (wgt C false u j))
  rw [H.fderiv]
  simp

theorem dot_space (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (u:ℝ) (z v:Z):
    fderiv ℝ (dotRow C hr hr1 x true u) z v=
      ∑j,wgt C true u j • fderiv ℝ (row C hr hr1 x j) z v:=by
  have he:dotRow C hr hr1 x true u=fun z=>∑j,wgt C true u j • row C hr hr1 x j z:=
    funext (dot_spare C hr hr1 x u)
  rw [he]
  have H:HasFDerivAt (fun y:Z=>∑j,wgt C true u j • row C hr hr1 x j y)
      (∑j,wgt C true u j • fderiv ℝ (row C hr hr1 x j) z) z:=
    HasFDerivAt.fun_sum fun j _=>(((row_smooth C hr hr1 x j).differentiable one_ne_zero) z).hasFDerivAt.const_smul (wgt C true u j)
  rw [H.fderiv]
  simp

theorem mixed_spare (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (u:ℝ) (z v:Z):
    HasDerivAt (fun t=>fderiv ℝ (clockRow C hr hr1 x true t) z v)
      (fderiv ℝ (dotRow C hr hr1 x true u) z v) u:=by
  simp_rw [value_space C hr hr1 x,dot_space C hr hr1 x]
  have h:HasDerivAt (fun t=>∑j,wgt C false t j • fderiv ℝ (row C hr hr1 x j) z v)
      (∑j,wgt C true u j • fderiv ℝ (row C hr hr1 x j) z v) u:=
    HasDerivAt.fun_sum (fun j _=>(wgt_dot C u j).smul_const _)
  exact h.const_add _

theorem mixed_cont (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (z v:Z):
    Continuous (fun t=>fderiv ℝ (dotRow C hr hr1 x true t) z v):=by
  simp_rw [dot_space C hr hr1 x]
  exact continuous_finsetSum _ (fun j _=>(wgt_cont C j).smul continuous_const)

theorem dot_pos_cont (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (z:Z):
    Continuous (fun t=>dotRow C hr hr1 x false t z):=by
  have h(t:ℝ):dotRow C hr hr1 x false t z=
      ∑j,wClockRate true C.p C.q C.L r t j • row C hr hr1 x j z:=by
    simpa only [VisitCoefficientAllClockRows.native,VisitCoefficientAllClockRows.datum,
      VisitCoefficientAllClockRows.coeff,clockRow,dotRow,ite_true,Bool.false_eq_true,ite_false,zero_add,row]
      using VisitCoefficientAllClockRows.native_eq C.frame hr hr1 x t true false true z
  simp_rw [h]
  apply continuous_finsetSum _
  intro j _
  have he(t:ℝ):wClockRate true C.p C.q C.L r t j=
      -((1/2:ℝ)/((C.q^2)^2/C.L)) *
      tensor C.p (value ((2^C.p)^2) t)
        (integ (2^C.p) (gradeWeight C.p (C.q^2)) 1) (slopeMid (2^C.p)) j:=by
    simp [wClockRate,angleTimeStripe,neg_mul]
  have hc:Continuous (fun t=>wClockRate true C.p C.q C.L r t j):=by
    simp_rw [he,tensor]
    exact (((value_cont _ _).mul_const _).mul_const _).const_mul _
  exact hc.smul (show Continuous (fun _ : ℝ=>row C hr hr1 x j z) from continuous_const)

theorem pos_jets (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    ContDiff ℝ 1 (clockRow C hr hr1 x false t) ∧
      ∀ z,HasDerivAt (fun u=>clockRow C hr hr1 x false u z) (dotRow C hr hr1 x false t z) t:=by
  have hA:90≤C.A:=by have:=C.hA;omega
  obtain ⟨h,_,hd⟩:=rows hA C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode false true x ht
  exact ⟨h.of_le (by simp),hd⟩

theorem residual_read (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (u:ℝ) (z:Z):
    localResidual C.frame hr hr1 u (x,z)=
      (1/2:ℝ) • (q0 C r x-out C r x (clockRow C hr hr1 x false u z))-
        dotRow C hr hr1 x true u z:=
  VisitCoefficientLocalZeroResidual.physical_read C hr hr1 x u z

theorem spare_zero (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E):
    clockRow C hr hr1 x true 0=(Prod.snd:Z→E):=by
  have hz(j:Cube C.p):wgt C false 0 j=0:=by
    let m:ℕ:=2^C.p
    have he:integ (m^2) (fun _=>1) 0 j.1=0:=by
      simp [integ,readRow,datumWeight,moments]
    change (1/2:ℝ)*(integ (m^2) (fun _=>1) 0 j.1 * value m 0 j.2.1 * value m (1/2) j.2.2 -
      integ (m^2) (fun _=>1) 0 j.1 * value m 1 j.2.1 * value m (1/2) j.2.2)=0
    rw [he]
    simp
  funext z
  simp only [value_spare,hz,zero_smul,sum_const_zero,add_zero]

/-- This is the exact leading local position/spare read before integrating
against the physical law. The direction v is the value of the actual
time-independent skew vector at this tape point; the identity holds for
every v and therefore needs no fresh-input or Gaussian bound. -/
theorem integrated (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (z v:Z)
    {u:ℝ} (hu:u∈Icc (0:ℝ) 1):
    let F:=out C r x
    let Cfit:=clockRow C hr hr1 x false
    let R:=localResidual C.frame hr hr1
    let H:=fun t=>fderiv ℝ (fun y:Z=>R t (x,y)) z v-
      (1/2:ℝ) • fderiv ℝ F (Cfit t z) (delta C hr hr1 x false t z v)
    delta C hr hr1 x true u z v+R u (x,z)=
      (1/2:ℝ) • (q0 C r x-F (Cfit 0 z))-v.2+(∫t in (0:ℝ)..u,H t):=by
  intro F Cfit R H
  let J:=fun t=>fderiv ℝ (clockRow C hr hr1 x true t) z v
  let S:=fun t=>(1/2:ℝ) • (q0 C r x-F (Cfit t z))-J t
  let H₀:=fun t=>-(1/2:ℝ) • fderiv ℝ F (Cfit t z) (dotRow C hr hr1 x false t z)-
    fderiv ℝ (dotRow C hr hr1 x true t) z v
  have hF:ContDiff ℝ 1 F:=smooth_out C hr x
  have hd(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt S (H₀ t) t:=by
    have hC:HasDerivAt (fun t=>Cfit t z) (dotRow C hr hr1 x false t z) t:=
      (pos_jets C hr hr1 x ht).2 z
    have hFD:=((hF.differentiable one_ne_zero (Cfit t z)).hasFDerivAt).comp_hasDerivAt t hC
    have hh:HasDerivAt (fun u=>(1/2:ℝ) • (q0 C r x-F (Cfit u z))-J u)
        ((1/2:ℝ) • (-(fderiv ℝ F (Cfit t z) (dotRow C hr hr1 x false t z)))-
          fderiv ℝ (dotRow C hr hr1 x true t) z v) t:=
      ((hFD.const_sub (q0 C r x)).const_smul (1/2:ℝ)).sub (mixed_spare C hr hr1 x t z v)
    simpa only [S,H₀,smul_neg,neg_smul] using hh
  have hH(t:ℝ)(ht:t∈Icc (0:ℝ) 1):H t=H₀ t:=by
    have hC:=((pos_jets C hr hr1 x ht).1.differentiable one_ne_zero z).hasFDerivAt
    have hFD:=((hF.differentiable one_ne_zero (Cfit t z)).hasFDerivAt).comp z hC
    have hA:90≤C.A:=by have:=C.hA;omega
    have hs:HasFDerivAt (dotRow C hr hr1 x true t) (fderiv ℝ (dotRow C hr hr1 x true t) z) z:=
      ((rows hA C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode true true x ht).2.1.differentiable (by simp) z).hasFDerivAt
    have he:(fun y:Z=>R t (x,y))=fun y=>
        (1/2:ℝ) • (q0 C r x-F (Cfit t y))-dotRow C hr hr1 x true t y:=
      funext (residual_read C hr hr1 x t)
    have hR:HasFDerivAt (fun y:Z=>(1/2:ℝ) • (q0 C r x-F (Cfit t y))-dotRow C hr hr1 x true t y)
        ((1/2:ℝ) • (-(fderiv ℝ F (Cfit t z)).comp (fderiv ℝ (Cfit t) z))-
          fderiv ℝ (dotRow C hr hr1 x true t) z) z:=
      ((hFD.const_sub (q0 C r x)).const_smul (1/2:ℝ)).sub hs
    unfold H H₀ delta
    rw [he,hR.fderiv]
    simp only [Cfit,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,neg_apply,map_sub]
    module
  have hCC:ContinuousOn (fun t=>Cfit t z) (Icc (0:ℝ) 1):=
    fun t ht=>((pos_jets C hr hr1 x ht).2 z).continuousAt.continuousWithinAt
  have hC0:ContinuousOn H₀ (Icc (0:ℝ) 1):=by
    apply ContinuousOn.sub _ (mixed_cont C hr hr1 x z v).continuousOn
    have hc:ContinuousOn (fun t=>fderiv ℝ F (Cfit t z) (dotRow C hr hr1 x false t z)) (Icc (0:ℝ) 1):=
      ((hF.continuous_fderiv (by norm_num)).comp_continuousOn hCC).clm_apply
        (dot_pos_cont C hr hr1 x z).continuousOn
    exact hc.const_smul (-(1/2:ℝ))
  have hHS:ContinuousOn H (Icc (0:ℝ) u):=
    (hC0.mono (Icc_subset_Icc_right hu.2)).congr (fun t ht=>hH t ⟨ht.1,ht.2.trans hu.2⟩)
  have hI:∫t in (0:ℝ)..u,H t=S u-S 0:=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hHS.intervalIntegrable_of_Icc hu.1)
    intro t ht
    rw [uIcc_of_le hu.1] at ht
    rw [hH t ⟨ht.1,ht.2.trans hu.2⟩]
    exact hd t ⟨ht.1,ht.2.trans hu.2⟩
  have hJ:J 0=v.2:=by
    dsimp only [J]
    rw [spare_zero]
    exact congrArg (fun D:Z→L[ℝ]E=>D v) fderiv_snd
  rw [hI]
  change _=(1/2:ℝ) • (q0 C r x-F (Cfit 0 z))-v.2+(S u-S 0)
  have hS:delta C hr hr1 x true u z v+R u (x,z)=S u:=by
    change delta C hr hr1 x true u z v+localResidual C.frame hr hr1 u (x,z)=S u
    rw [residual_read]
    unfold delta S J
    abel
  rw [hS,show S 0=(1/2:ℝ) • (q0 C r x-F (Cfit 0 z))-v.2 by simp only [S,hJ]]
  abel

end
end ColdStartV13.VisitImpulseLocalLeadingClock
#print axioms ColdStartV13.VisitImpulseLocalLeadingClock.mixed_spare
#print axioms ColdStartV13.VisitImpulseLocalLeadingClock.integrated
