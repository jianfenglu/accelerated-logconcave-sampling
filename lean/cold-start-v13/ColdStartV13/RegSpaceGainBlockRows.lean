import ColdStartV13.ImplicitRowKernelBlocks
import ColdStartV13.RegSpaceVolterraEuclidean
import ColdStartV13.RegSpaceEuclideanCaps
import ColdStartV13.RegSpaceJointContinuity

/-!
# Actual positive-width posterior, represented gain kernel, and all physical input blocks
-/

namespace ColdStartV13.RegSpaceGainBlockRows

open Filter Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.GibbsCurvature ColdStartV13.HeatMomentJoint
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowFiniteRecurrence ColdStartV13.ImplicitRowLeastBudget
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowPathOrderTerms ColdStartV13.ImplicitRowVolterraEuclidean
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceJointContinuity
open ColdStartV13.RegSpaceEuclideanCaps ColdStartV13.RegSpaceVolterraEuclidean
open ColdStartV13.ImplicitRowKernelExact ColdStartV13.ImplicitRowKernelBlocks
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open scoped ContDiff

noncomputable section

universe u
variable {B ι : Type u} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1200000 in
/-- The actual analytic positive-width posterior, not an abstract
multilinear force bound, drives the normalized continuum
H=aI estimate for actual represented signed gain kernels,
including every physical center and observation input block. -/
theorem normalized_actual_posterior_gain_block_rows (out : B) {U : V ι→ℝ} {κ : ℝ} {a : NNReal} {h : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hh : 0<h)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (r : C(UnitInterval,ℝ)) (hr : ∀ t,h≤r t) (hr1 : ∀ t,r t≤1)
    (K : ℝ→ℝ→ℝ) (hK : ∀ i,Integrable (K i) pathMeasure)
    (P : C(UnitInterval,V ι)→L[ℝ]C(UnitInterval,V ι))
    (hP : ∀ v i,P v (projIcc (0:ℝ) 1 zero_le_one i)=∫ t,K i t • extend v t ∂pathMeasure)
    (Lft : C(UnitInterval,V (B×ι))→L[ℝ]C(UnitInterval,V (B×ι)))
    (hLft : ∀ v i,Lft v (projIcc (0:ℝ) 1 zero_le_one i)=∫ t,K i t • extend v t ∂pathMeasure)
    (Y d Q : V (B×ι)→C(UnitInterval,V ι))
    (hY : ContDiff ℝ ω Y) (hd : ContDiff ℝ ω d) (hQ : ContDiff ℝ ω Q)
    (hEq : ∀ y,Y y-d y=P (Q y))
    (hFQ : ∀ y t,extend (Q y) t=normalizedPathForce U a h r t (extend (Y y) t))
    (η : ℝ→B→ℝ) (z : ℝ→V ι) (hη : ∀ t,energy (η t)≤1)
    (hAff : ∀ y t,extend (d y) t=affineRead (η t) (z t) y)
    (x : V (B×ι)) {L : ℝ} (hL : 0≤L) (hα : (a:ℝ)*L≤1/8)
    (hMass : ∀ i,(∫ t,|K i t| ∂pathMeasure)≤L)
    {k : ℕ} (hk' : 0<k) :
    ((a:ℝ)*L)*(8:ℝ)^k ∈ budgetSet (rowTensor
      (fun y t=>includeBlock out (extend (Y y) t))
      (fun y t=>includeBlock out (extend (d y) t)) x k)
      (fun _ w=>Real.sqrt (energy w)) := by
  let F := scaledPotential U a
  let f := normalizedPathForce U a h r
  have ha' : (0:ℝ)<a := ha
  have hLF := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hdU a hLip
  have hdF : Differentiable ℝ F :=
    hdU.comp (show Differentiable ℝ (fun x : V ι=>Real.sqrt (a:ℝ)•x) by fun_prop)
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.mpr ⟨hdF,hLF.continuous⟩
  have hZ : Integrable (fun z=>Real.exp (-F z)) volume :=
    scaled_integrable ha' (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hdU.continuous x₀ hmode)
  have hrLo (t : ℝ) : h≤extend r t := hr (projIcc (0:ℝ) 1 zero_le_one t)
  have hrHi (t : ℝ) : extend r t≤1 := hr1 (projIcc (0:ℝ) 1 zero_le_one t)
  have hpc (t : ℝ) : ContDiff ℝ ω (posteriorForce F (extend r t)) :=
    posteriorForce_contDiff F ha hF hLF hZ (hh.trans_le (hrLo t))
  have hfc (t : ℝ) : ContDiff ℝ ω (f t) := by
    let u : V ι→V ι := fun v=>h•v
    have hu : ContDiff ℝ ω u := by unfold u; fun_prop
    exact ((hpc t).comp hu).const_smul _
  have hp (n : ℕ) : Continuous (fun t=>jet (f t) (extend (Y x) t) n) := by
    let T := fun t : ℝ=>(extend r t,h•extend (Y x) t)
    have hT : Continuous T :=
      (extend r).continuous.prodMk ((extend (Y x)).continuous.const_smul h)
    have hC := (posteriorForce_jet_joint_continuousOn F hZ n).comp_continuous hT
      (fun t=>hh.trans_le (hrLo t))
    have hf' (t : ℝ) : f t=rescale h⁻¹ h (posteriorForce F (extend r t)) 0 := by
      funext y
      simp [f,normalizedPathForce,F,rescale]
    simp_rw [hf',jet_rescale _ (hpc _),zero_add]
    exact hC.const_smul (h⁻¹*h^n)
  apply actual_kernel_normalized_block_rows out K hK P hP Lft hLft f Y d Q hY hd hQ hfc hEq hFQ
    η z hη hAff x ha'.le hL hα hMass hp _ hk'
  intro j n hn
  exact normalized_posteriorForce_euclidean_caps hk ha hh (hrLo j) (hrHi j)
    hsc hdU hLip x₀ hmode (extend (Y x) j) hn

end
end ColdStartV13.RegSpaceGainBlockRows
