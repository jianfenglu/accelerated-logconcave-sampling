import ColdStartV13.V13SignedAngularPackedInverse
import ColdStartV13.V13SignedAngularOriginalReadoutPrice
import ColdStartV13.V13SignedAngularSpatialAnalytic
import ColdStartV13.V13SignedAngularInverseSpatialBank
open Set Filter Finset MeasureTheory
open scoped Topology ContDiff NNReal
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowTaylor
open ColdStartV13.SignedAngularSource ColdStartV13.ImplicitRowStarCML
open ColdStartV13.SignedAngularCenterColumn ColdStartV13.SignedAngularPackedObservation
open ColdStartV13.SignedAngularPackedObservationPrice ColdStartV13.SignedAngularPackedInverse
open ColdStartV13.SignedAngularInversePrice ColdStartV13.SignedAngularOriginalReadoutPrice
open ColdStartV13.SignedAngularMatrixJetCurry ColdStartV13.SignedAngularMatrixJetJoin
open ColdStartV13.SignedAngularInverseSpatialBank ColdStartV13.SignedAngularRadiusCancellation
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalRows
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.GainFieldLipschitz ColdStartV13.GainActualForwardClock ColdStartV13.CurvatureBridge
open ColdStartV13.ClockMatrixInverse (jetMatrix)
open ColdStartV13.ClockAllSlotMatrixProduct (matrixTensor)
namespace ColdStartV13.SignedAngularOriginalInverseBank
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "X"=>E×(E×E)
local notation "D"=>V (Option Bool×ι)
local notation "Path"=>C(UnitInterval,E)

set_option maxHeartbeats 1100000 in
/-- Actual prefix inverse spatial coefficients at the original frozen
endpoint ρ. The same two signed force prefix integrals determine
the chart and inverse; no jet estimates of the inverse are assumed. -/
theorem original_inverse_bank {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hd:t^2+θ^2<1)
    (Y Q:D→Path)
    (hY:∀p,Y p=affine r t θ p+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u))
    (u:UnitInterval) (p:D) (L:ℕ) :
    let ρ:=Real.sqrt (1-t^2-θ^2)
    let Φ:=fun p=>packL (lifted r t θ (Q ∘ packL) u (unpackL p))
    let J:=fun q=>(fderiv ℝ Φ q).inverse
    let b:=128*(2*(L:ℝ)+1)
    ∀ n≤2*L, let T:=matrixTensor (jetMatrix ρ p (entries J) n)
      let c:=4*(2*b*((2*L:ℕ)+1)*(1+4*b))^n
      allSplits T c ∧ allTests T (fun _ w=>Real.sqrt (energy w)) c:=by
  intro ρ Φ J b
  have hρ:0<ρ:=Real.sqrt_pos.mpr (by linarith)
  have hb:0<b:=by dsimp [b]; positivity
  have hQC:=ColdStartV13.SignedAngularSpatialAnalytic.actual_force_spatial_analytic hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hd Y Q hY hQ
  have hΦ:ContDiff ℝ ω Φ:=packed_chart_smooth r t θ Q hQC u
  let A:=fderiv ℝ Φ
  have hA:ContDiff ℝ ω A:=hΦ.fderiv_right (by simp)
  let a₀:NNReal:=⟨a,ha.le⟩
  let F:=scaledPotential U a
  have hF : ContDiff ℝ 1 F := by
    let C:E→L[ℝ]E:=Real.sqrt a • ContinuousLinearMap.id ℝ E
    exact hU.comp C.contDiff
  have hGrad:=lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
  have hInt:=scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk))
    hsc hU.continuous x₀ hmode)
  have hF₁(s:ℝ)(hs:0<s)(hs₁:s≤1):LipschitzWith a₀ (posteriorForce F s):=by
    have he:meanForce (gibbs F) F s=posteriorForce F s:=
      funext (meanForce_eq_gradient_smoothed hF hGrad hInt hs)
    rw [←he]
    exact actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode s hs hs₁
  have hbase(q:D):(A q).IsInvertible ∧ ‖J q‖≤4:=by
    have H:=full_spatial_price (a:=a₀) hr hr1 hd hsmall hF₁ (Y ∘ packL) (Q ∘ packL)
      ((hQC.comp packL.contDiff).differentiable (by simp))
      (fun v=>hY (packL v)) (fun v s=>hQ (packL v) s) u (unpackL q)
    exact packed_inverse_base Q hQC u q H.2.2.1 H.2.2.2
  have hJ:ContDiff ℝ ω J:=contDiff_iff_contDiffAt.mpr fun q=>
    ((hbase q).1.contDiffAt_map_inverse (n:=ω)).comp q hA.contDiffAt
  have hRows(n:ℕ)(hn:0<n)(hn':n≤2*L):
      allSplits (leftTensor (jet A p n)) (b*b^n /(ρ^n*(n.factorial:ℝ))):=by
    let c:=a*(128*r)^(n+1)*(r*ρ)/(r*ρ)^(n+1)
    have hc:0≤c:=by dsimp [c]; positivity
    have hRow(j:Bool)(s:UnitInterval):
        allSplits (coeffTensor (jet (fun x=>includeBlock (some j) (Q x s)) p (n+1))) c ∧
        allTests (coeffTensor (jet (fun x=>includeBlock (some j) (Q x s)) p (n+1)))
          (fun _ w=>Real.sqrt (energy w)) c:=by
      have H:=actual_signed_readout_budget hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hd Y Q hY hQ
        (some j) p (n+1) (Nat.succ_pos n)
      simpa only [rowTensor,sub_zero,ImplicitRowVolterra.extend,c,ρ,ContinuousMap.coe_IccExtend,Set.IccExtend_val] using (H.2 (s:ℝ))
    have hD:=packed_price r t θ hr.le hd Q hQC u p (n+1) (by omega) hc hRow
    have hBound:=b_all_splits Φ p n hD
    let d:=ρ^n*(n.factorial:ℝ)
    have hd₀:0<d:=by dsimp [d]; positivity
    have hrad:d*((n+1:ℕ):ℝ)*(2*r*c)=2*a*r^2*(((n+1).factorial:ℝ)*(128:ℝ)^(n+1)):=by
      rw [←radius_cancel a r ρ ha hr hρ n]
      change d*((n+1:ℕ):ℝ)*(2*r*c)=2*a*r^2*(((n+1).factorial:ℝ)*(ρ^n/(a*r))*c)
      dsimp [d]
      rw [Nat.factorial_succ,Nat.cast_mul]
      field_simp
    have hA₀:0≤2*a*r^2:=by positivity
    have hA₁:2*a*r^2≤1:=by
      have hrr:=pow_le_one₀ hr.le hr1 (n:=2)
      have hprod:=mul_le_mul_of_nonneg_left hrr (show 0≤2*a by positivity)
      linarith
    have hh:((n+1:ℕ):ℝ)*(2*r*c)≤b*b^n/d:=by
      apply (le_div_iff₀ hd₀).mpr
      rw [mul_comm (((n+1:ℕ):ℝ)*(2*r*c)) d]
      have hh':d*(((n+1:ℕ):ℝ)*(2*r*c))=2*a*r^2*(((n+1).factorial:ℝ)*(128:ℝ)^(n+1)):=by simpa only [mul_assoc] using hrad
      rw [hh']
      calc
        _≤((n+1).factorial:ℝ)*(128:ℝ)^(n+1):=mul_le_of_le_one_left (by positivity) hA₁
        _≤b^(n+1):=finite_order_budget L n hn'
        _=b*b^n:=pow_succ' b n
    intro s hs hs' v w
    exact (hBound.1 s hs hs' v w).trans (by gcongr)
  simpa only [Nat.cast_add,Nat.cast_one] using inverse_bank ρ hρ.le p A J hA hJ
    (fun q=>(hbase q).1.self_comp_inverse) (fun q=>(hbase q).1.inverse_comp_self)
    (2*L) hb.le (hbase p).2 hb hRows hρ
end
end ColdStartV13.SignedAngularOriginalInverseBank
#print axioms ColdStartV13.SignedAngularOriginalInverseBank.original_inverse_bank

