import ColdStartV13.V13GainCombinedRows
import ColdStartV13.V13GainCAngularPath
import ColdStartV13.V13GainCCenterDerivative
import ColdStartV13.V13GainCFirstReadPath
import ColdStartV13.V13GainCHessianTime
import ColdStartV13.V13GainCFirstPrefix
import ColdStartV13.V13GainCPathRowTypes
import ColdStartV13.V13GainCFirstIntegrand
import ColdStartV13.V13GainCActualFirstGaussian

/-!
# First actual angular C Gaussian-column split on the scheduled path

Every bound is obtained from the same signed continuum solution as
the true coefficient. The theorem concerns the external, once
differentiated Gaussian column; it does not cover higher orders.
-/
namespace ColdStartV13.V13ScheduledGainBHFirstRows

open Set MeasureTheory Filter ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.GibbsCurvature ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel
open ColdStartV13.ImplicitRowFiniteRecurrence ColdStartV13.ImplicitRowLeastBudget
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceOperatorNorm
open ColdStartV13.V13GainPhysicalC ColdStartV13.V13GainCOrderedPhysical ColdStartV13.V13GainCAngularPath
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13ScheduledAngularC
open ColdStartV13.V13GainPhysicalSolution ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.V13GainCombinedRows ColdStartV13.V13GainCCenterDerivative ColdStartV13.V13GainCPathFromRows
open ColdStartV13.V13GainCFirstReadPath ColdStartV13.V13GainCHessianTime
open ColdStartV13.V13GainCFirstPrefix ColdStartV13.V13GainCFirstMeas
open ColdStartV13.V13GainCFirstIntegrand ColdStartV13.V13GainCFirstAssemble
open ColdStartV13.V13GainCPadding ColdStartV13.V13GainCFirstHessian
open ColdStartV13.V13GainCFirstForce ColdStartV13.V13GainCFirstCalculus
open ColdStartV13.V13GainCFirstActualColumns ColdStartV13.V13GainProductSobolev
open ColdStartV13.VisitGrid ColdStartV13.VisitShift
open private ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13GainCOrderedPhysical.prefix_stronglyMeasurable from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open scoped ContDiff Topology

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 750000 in
theorem scheduled_actual_BH_first_rows
    {U : V ι→ℝ} {κ : ℝ} {A K N : ℕ}
    (hk : 1≤κ) (hK : 1≤K) (hn : 2≤Precision.n A K) (hA : 5≤A)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    {r δ : ℝ} (row : VisitScales.InScope (Precision.q A K) N r δ)
    (p : ℕ) (L v z : ℝ) (hL : 2≤L) (hv : v∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let a : NNReal := ⟨Precision.a A K,(Precision.a_pos hK).le⟩
    let R := VisitScales.R (Precision.q A K) (r*δ)
    let t := time p R v
    let θ := tilt R L z
    let ρ := radial t θ
      let g := orderedGain t θ
    let d : Joint (ι:=ι)→L[ℝ] C(UnitInterval,V ι) := gainAffinePath r g
    let w := fun j=>-(r^2) • g j
    let F := scaledPotential U a
    ∃ Y : Joint (ι:=ι)→C(UnitInterval,V ι), ContDiff ℝ ω Y ∧
      (∀ y i, extend (Y y-d y) i = ∫ s,gainKernel w (slope t θ) i s •
        posteriorForce F (extend (width r t θ) s) (extend (Y y) s) ∂pathMeasure) ∧
      AngularRows (a:ℝ) r ρ
        (fun y s=>fderiv ℝ (fun z=>posteriorForce F (extend (width r t θ) s) (extend (Y z) s)) y)
        (fun y s=>fderiv ℝ (posteriorForce F (extend (width r t θ) s)) (extend (Y y) s)) := by
  intro a R t θ ρ g d w F
  obtain ⟨hq,hq1,_⟩ := VisitScales.schedule_q hK hn
  obtain ⟨hr,hr1,hδ,hcap,_⟩ := row.bounds hq hq1
  obtain ⟨_,hR1,_⟩ := VisitScales.one_step hq hq1 (mul_pos hr (by linarith : 0<δ)) hcap
  have hR : 0<R := VisitScales.R_pos hq (r*δ)
  have hDisk : t^2+θ^2<1 := (graded_gain_disk p hR hR1 hL hv hz).1
  have hρ : 0<ρ := Real.sqrt_pos.mpr (by linarith : 0<1-t^2-θ^2)
  let W := width r t θ
  have hW (s : ℝ) : r*ρ≤extend W s ∧ extend W s≤1 := (width_bounds hr hr1 hDisk _).2
  have hWp (s : ℝ) : 0<extend W s := (mul_pos hr hρ).trans_le (hW s).1
  have hWp' (s : UnitInterval) : 0<W s := (mul_pos hr hρ).trans_le (width_bounds hr hr1 hDisk s).2.1
  have ha : 0<a := Precision.a_pos hK
  have hA8 : (a:ℝ)≤1/128 := scheduled_a_le hK hn hA
  have hLu : LipschitzWith 1 (fderiv ℝ U) := LipschitzWith.of_dist_le_mul
    (fun x y=>by simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using hLip x y)
  have hUc : ContDiff ℝ 1 U := contDiff_one_iff_fderiv.mpr ⟨hdU,hLu.continuous⟩
  have hLF := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hdU a hLip
  have hFc : ContDiff ℝ 1 F := hUc.comp (show ContDiff ℝ 1 (fun u : V ι=>Real.sqrt (a:ℝ) • u) by fun_prop)
  have hSF : StrongConvexOn univ ((a:ℝ)*κ⁻¹) F :=
    ColdStartV13.V13PosteriorForce.scaled_strongConvexOn a.coe_nonneg hsc
  have hCV : ConvexOn ℝ univ F := strongConvexOn_zero.mp (hSF.mono (by positivity))
  have hZ : Integrable (fun z=>Real.exp (-F z)) volume :=
    scaled_integrable (show (0:ℝ)<a from ha)
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hdU.continuous x₀ hmode)
  have hP (s : ℝ) := posteriorForce_contDiff F ha hFc hLF hZ (hWp s)
  obtain ⟨Y,hY,hEq,hXY⟩ := scheduled_actual_combined_rows hk hK hn hA hsc hdU hLip
    x₀ hmode row p L v z hL hv hz
  refine ⟨Y,hY,hEq,?_⟩
  let Q := fun s y=>posteriorForce F (extend W s) (extend (Y y) s)
  let B₀ := fun y s=>fderiv ℝ (Q s) y
  let H₀ := fun y s=>fderiv ℝ (posteriorForce F (extend W s)) (extend (Y y) s)
  let B := fun s=>fderiv ℝ (actualPaddedQ F W Y s)
  let H := fun s=>padHessian (none : Option Bool) F (extend W s) (fun y=>extend (Y y) s)
  let haR : NNReal := ⟨r*ρ/2,by positivity⟩
  have hWb (s : UnitInterval) : 2*(haR:ℝ)≤W s := by
    change 2*(r*ρ/2)≤W s
    rw [show 2*(r*ρ/2)=r*ρ by ring]
    exact (width_bounds hr hr1 hDisk s).2.1
  obtain ⟨hQ,hBm,hBDm⟩ := actualPaddedQ_path_regular F ha hFc hCV hLF hZ W hWp'
    (R:=haR) (by change 0<r*ρ/2; positivity) hWb Y hY
  have hB (s : ℝ) : Differentiable ℝ (B s) :=
    ((hQ s).fderiv_right (m:=ω) (by simp)).differentiable (by simp)
  have hQeq (s : ℝ) : actualPaddedQ F W Y s =
      (fun y : Joint (ι:=ι)=>includeBlock (none : Option Bool)
        (posteriorForce F (extend W s) (extend (Y y) s))) := by
    funext y
    rfl
  have hBv (s : ℝ) (x : Joint (ι:=ι)) : ‖B s x‖≤32*(a:ℝ)*r := by
    have hJet := (((hXY none x 1 (by decide)).2).2 s).1
    have hBase : allSplits (coeffTensor (jet (actualPaddedQ F W Y s) x 1))
        ((a:ℝ)*(32*r)^1*(r*ρ)/(r*ρ)^1) := by
      rw [hQeq]
      simpa only [rowTensor,sub_zero,W,F,a,t,θ,R,ρ] using hJet
    have he : (a:ℝ)*(32*r)^1*(r*ρ)/(r*ρ)^1=32*(a:ℝ)*r := by
      rw [pow_one,pow_one,mul_div_cancel_right₀ _ (mul_pos hr hρ).ne']
      ring
    have hj := he ▸ hBase
    have hh := multilinear_norm_le_split (by decide : (0:ℕ)<1) _ (by positivity) hj
    simpa only [jet,Nat.factorial_one,Nat.cast_one,inv_one,one_smul,norm_iteratedFDeriv_one,B] using hh
  have hBcut (x : Joint (ι:=ι)) (s : ℝ) :
      firstCuts ρ (B s) x (2048*(a:ℝ)*r) ∧
        ‖fderiv ℝ (B s) x‖≤2048*(a:ℝ)*r/ρ := by
    obtain ⟨hs,ht⟩ := ((hXY none x 2 (by decide)).2).2 s
    exact firstCuts_scaled_source_force (actualPaddedQ F W Y s) x a.coe_nonneg hr hρ
      (by rw [hQeq]; simpa only [rowTensor,sub_zero,W,F,a,t,θ,R,ρ] using hs)
      (by rw [hQeq]; simpa only [rowTensor,sub_zero,W,F,a,t,θ,R,ρ] using ht)
  have hBident (x : Joint (ι:=ι)) (s : ℝ) : B s x=padRead (B₀ x s) := by
    let e := ContinuousMap.evalCLM ℝ (projIcc (0:ℝ) 1 zero_le_one s) (M:=V ι)
    have hQs : Differentiable ℝ (Q s) :=
      ((hP s).differentiable (by simp)).comp (e.differentiable.comp (hY.differentiable (by simp)))
    exact ((inj (ι:=ι)).hasFDerivAt.comp x (hQs x).hasFDerivAt).fderiv
  have hHident (x : Joint (ι:=ι)) (s : ℝ) : H s x=padPhysical (H₀ x s) := rfl
  have hHv (s : ℝ) (x : Joint (ι:=ι)) : ‖H s x‖≤(a:ℝ) := by
    rw [hHident]
    have hH₀ := posterior_hessian_norm_le hk ha (hWp s) (hW s).2 hUc hsc hLip x₀ hmode (extend (Y x) s)
    calc
      _ ≤ ‖inj (ι:=ι)‖*(‖H₀ x s‖*‖ColdStartV13.V13GainCPadding.proj (ι:=ι)‖) := (opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1*((a:ℝ)*1) := mul_le_mul inj_norm_le (mul_le_mul hH₀ proj_norm_le (norm_nonneg _) a.coe_nonneg) (by positivity) zero_le_one
      _ = _ := by ring
  have hY3 (s : ℝ) (x : Joint (ι:=ι)) : ‖fderiv ℝ (fun y=>extend (Y y) s) x‖≤3*r :=
    actual_center_derivative_norm hr a.coe_nonneg hA8 (mul_pos hr hρ) g
      (fun u=>orderedGain_bound hDisk.le u) Y (hY.differentiable (by simp)) x s
      ((hXY none x 1 (by decide)).1)
  have hHcut (s : ℝ) (x : Joint (ι:=ι)) :
      Differentiable ℝ (H s) ∧ firstCuts ρ (H s) x (24*(a:ℝ)) :=
    actual_composed_H_firstCuts hk ha hr hρ (hW s).1 (hW s).2 hsc hdU hLip x₀ hmode
      none (fun y=>extend (Y y) s)
      ((ContinuousMap.evalCLM ℝ (projIcc (0:ℝ) 1 zero_le_one s) (M:=V ι)).differentiable.comp
        (hY.differentiable (by simp))) x (hY3 s x)
  have hHm (x : Joint (ι:=ι)) :=
    hessian_time_continuous F hZ W hWp Y (hY.differentiable (by simp)) hP none x
  have hBeq (s : ℝ) : (fun y=>padRead (B₀ y s))=B s := funext fun y=>(hBident y s).symm
  have hHeq (s : ℝ) : (fun y=>padPhysical (H₀ y s))=H s := funext fun y=>(hHident y s).symm
  change AngularRows (a:ℝ) r ρ B₀ H₀
  constructor
  · intro s
    rw [hBeq s]
    exact hB s
  · intro s y
    rw [← hBident]
    exact hBv s y
  · intro s y
    rw [hBeq s]
    exact (hBcut y s).1
  · intro s y
    rw [hBeq s]
    exact (hBcut y s).2
  · intro y
    simp_rw [← hBident]
    exact (hBm y).stronglyMeasurable
  · intro y
    simp_rw [hBeq]
    exact (hBDm y).stronglyMeasurable
  · intro s
    rw [hHeq s]
    exact (hHcut s (0 : Joint (ι:=ι))).1
  · intro s y
    rw [← hHident]
    exact hHv s y
  · intro s y
    rw [hHeq s]
    exact (hHcut s y).2
  · intro y
    simp_rw [← hHident]
    exact (hHm y).1.stronglyMeasurable
  · intro y
    simp_rw [hHeq]
    exact (hHm y).2.stronglyMeasurable

end
end ColdStartV13.V13ScheduledGainBHFirstRows
