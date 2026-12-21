import ColdStartV13.VisitFreshRawOp
import ColdStartV13.ClockAxisInverseSmooth
import ColdStartV13.GainAxisInverseOperator

namespace ColdStartV13.VisitFreshActualDM
open ColdStartV13.ClockAxisInverseSmooth ColdStartV13.GainAxisInverseOperator ColdStartV13.ClockActualIdealJointBanks
open private ColdStartV13.ClockActualIdealJointBanks.axisPrice_nonneg from ColdStartV13.ClockActualIdealJointBanks

open Set MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.V13PosteriorForce ColdStartV13.GainAxisSharpGeometry
open ColdStartV13.ClockActualAxisWeightedEndpoints (units)
open ColdStartV13.ClockActualAxisWeightedWitness ColdStartV13.ClockActualAxisReadout
open ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.GainAxisNativeJacobian
open ColdStartV13.ClockActualJointSkew ColdStartV13.GainActualForwardClock
open scoped ContDiff
open private ColdStartV13.ClockFittedAllSlots.flow_inverse_witness
  ColdStartV13.ClockFittedAllSlots.raw0Equiv ColdStartV13.ClockFittedAllSlots.raw1Equiv
  ColdStartV13.ClockFittedAllSlots.raw2Equiv from ColdStartV13.ClockFittedAllSlots

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι
local notation "J" => V (Option Bool×ι)
local notation "Op" => W→L[ℝ]W

set_option maxHeartbeats 900000 in
/-- Uniform-in-(x,w) first native operator derivative of the true skew M,
with polynomial prices read from the actual physical banks, for any selected
exact scalar gain chart. The inverse bound is obtained from Gronwall. -/
theorem actual_derivative {U : W→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hSmall : a*(r*s)^2≤1/8) (S : (W×W)→ℝ→W)
    (hS : ∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (x w : W) (φ : W≃W) (hφ : ∀ w,φ w=S (x,w) s) :
    let A₀ : W×W→W := fun p=>S p s
    let M : W→Op := fun y=>-((fderiv ℝ φ.symm (φ y)).comp (centerJac A₀ x y))
    let j := Real.exp (a*r^2*s)
    let aP := axisPrice a r s (some ())
    let cP := axisPrice a r s none
    let e : Price := (j+1,j*(aP 0).2)
    let p1 := sv1 e (aP 1) (cP 0) (cP 1)
    ContDiff ℝ 2 M ∧ ‖fderiv ℝ M w‖≤(Fintype.card ι:ℝ)^3*p1.1 := by
  intro A₀ M j aP cP e p1
  let HH := actualAxisQuadratic (U:=U) a r s S x w
  have hT : ContDiff ℝ ω A₀ := actual_axis_solution_endpoint_smooth hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS
  have hφ' : ContDiff ℝ ω φ := by
    rw [show (⇑φ : W→W)=fun y=>A₀ (x,y) from funext hφ]
    exact hT.comp (contDiff_const.prodMk contDiff_id)
  have hψ : ContDiff ℝ 3 φ.symm := (actual_axis_inverse_smooth hk ha hr hr1 hU hsc hLip x₀ hmode
    hs hs1 S hS x φ hφ (hφ'.of_le (by simp))).of_le (by simp)
  have hJop := actual_axis_inverse_operator hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x S hS φ hφ w
  let A := fderiv ℝ φ
  let L : W→Op := fun y=>fderiv ℝ φ.symm (φ y)
  let C := centerJac A₀ x
  obtain ⟨hA,hL,hAL,hLA⟩ := ColdStartV13.ClockFittedAllSlots.flow_inverse_witness φ (hφ'.of_le (by simp)) hψ
  have hC := centerJac_smooth A₀ (hT.of_le (by simp)) x
  have hM : ContDiff ℝ 2 M := (hL.clm_comp hC).neg
  have hNat1 (y : W) : nativeJac (fun x y=>S (x,y) s-y) (some ()) x y =
      A y-ContinuousLinearMap.id ℝ W := by
    rw [show A=fderiv ℝ (fun y=>A₀ (x,y)) from congrArg (fderiv ℝ) (funext hφ)]
    exact (axis_residual_native_read A₀ (hT.of_le (by simp)) x y).2
  have hNat0 (y : W) : nativeJac (fun x y=>S (x,y) s-y) none x y=C y :=
    (axis_residual_native_read A₀ (hT.of_le (by simp)) x y).1
  have hN := actual_axis_solution_marked_banks hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x w (some ())
  have hC' := actual_axis_solution_marked_banks hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x w none
  dsimp only at hN hC'
  rw [funext hNat1,b1_sub_id A w ((hA.differentiable (by norm_num)) w),
    b2_sub_id A w (hA.differentiable (by norm_num))] at hN
  obtain ⟨_,ha0,ha1,ha2⟩ := hN
  rw [funext hNat0] at hC'
  obtain ⟨_,hc0,hc1,hc2⟩ := hC'
  have hHH : ∀ v,0≤HH v := actualAxisQuadratic_nonneg hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 S x w
  have hE := actual_inverse_deviation_b0 A L w (fun v=>Real.sqrt (HH v))
    ha0 (hAL w) (hLA w) hJop
  have hPos (q : Option Unit) (n : ℕ) : 0≤(axisPrice a r s q n).1 :=
    ColdStartV13.ClockActualIdealJointBanks.axisPrice_nonneg ha.le hr hs.le q n
  have hj : 0≤j := (norm_nonneg _).trans hJop
  have he : 0≤e.1 := by dsimp [e]; positivity
  obtain ⟨_,hM1,_⟩ := actual_skew_allSlots A L C w hA hL hC hAL hLA
    (fun v=>Real.sqrt (HH v)) (fun _=>Real.sqrt_nonneg _) he
    (hPos (some ()) 1) (hPos (some ()) 2) (hPos none 0) (hPos none 1) (hPos none 2)
    hE ha1 ha2 hc0 hc1 hc2
  change Bound (b1 M w) (fun v=>Real.sqrt (HH v)) p1.1 p1.2 at hM1
  have hp1 : 0≤p1.1 := by
    have h1 : 0≤(aP 1).1 := hPos (some ()) 1
    have h2 : 0≤(cP 0).1 := hPos none 0
    have h3 : 0≤(cP 1).1 := hPos none 1
    dsimp only [p1,sv1,jl,jr,js,pc,pa]
    positivity
  exact ⟨hM,VisitFreshRawOp.derivative M w hp1 hM1⟩
#print axioms actual_derivative
end
end ColdStartV13.VisitFreshActualDM
