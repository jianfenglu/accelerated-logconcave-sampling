import ColdStartV13.V13ScheduledGainBHFirstRows
import ColdStartV13.V13GainCPathFromRows
import ColdStartV13.V13GainCAngularPath
import ColdStartV13.V13GainCCenterDerivative
import ColdStartV13.V13GainCFirstReadPath
import ColdStartV13.V13GainCHessianTime
import ColdStartV13.V13GainCFirstPrefix
import ColdStartV13.V13GainCFirstIntegrand
import ColdStartV13.V13GainCActualFirstGaussian

/-!
# First actual angular C Gaussian-column split on the scheduled path

Every bound is obtained from the same signed continuum solution as
the true coefficient. The theorem concerns the external, once
differentiated Gaussian column; it does not cover higher orders.
-/
namespace ColdStartV13.V13ScheduledAngularCFirst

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
open ColdStartV13.V13ScheduledGainBHFirstRows ColdStartV13.V13GainCPathFromRows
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
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open scoped ContDiff Topology

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 450000 in
theorem scheduled_angular_C_first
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
      ∀ x y,
        let Q := fun s y=>posteriorForce F (extend (width r t θ) s) (extend (Y y) s)
        let B := fun y s=>fderiv ℝ (Q s) y
        let H := fun y s=>fderiv ℝ (posteriorForce F (extend (width r t θ) s)) (extend (Y y) s)
        let C := originalAngularC r R L t θ B H
        splitBound (fun i (q : (Bool×ι)×(Bool×ι))=>D ρ q.1 (sourceCField C x i q.2) y) (L^10) := by
  intro a R t θ ρ g d w F
  obtain ⟨hq,hq1,_⟩ := VisitScales.schedule_q hK hn
  obtain ⟨hr,hr1,hδ,hcap,_⟩ := row.bounds hq hq1
  obtain ⟨_,hR1,_⟩ := VisitScales.one_step hq hq1 (mul_pos hr (by linarith : 0<δ)) hcap
  have hR : 0<R := VisitScales.R_pos hq (r*δ)
  have hgeom : Geometry R L t θ := by
    obtain ⟨h0,h1⟩ := time_bounds p R hv.1 hv.2
    exact ⟨hR,hR1,hL,h0,h1,tilt_abs (by linarith) hz.1 hz.2⟩
  have hDisk : t^2+θ^2<1 := (graded_gain_disk p hR hR1 hL hv hz).1
  have hρ : 0<ρ := Real.sqrt_pos.mpr (by linarith : 0<1-t^2-θ^2)
  obtain ⟨Y,hY,hEq,hBH⟩ := scheduled_actual_BH_first_rows hk hK hn hA hsc hdU hLip
    x₀ hmode row p L v z hL hv hz
  refine ⟨Y,hY,hEq,?_⟩
  intro x y Q B H C
  have hPrior : AngularRows (a:ℝ) r ρ B H := hBH
  obtain ⟨hD,hcut⟩ := originalAngularC_first hr.le hr1 hρ a.coe_nonneg
    (scheduled_a_le hK hn hA) hL hgeom B H hPrior (x+gaussianInclusion y)
  exact actual_sourceCField_first_cut C x y hD hcut

end
end ColdStartV13.V13ScheduledAngularCFirst
