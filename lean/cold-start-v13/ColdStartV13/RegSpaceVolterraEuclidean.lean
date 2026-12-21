import ColdStartV13.ImplicitRowVolterraEuclidean
import ColdStartV13.RegSpaceEuclideanCaps
import ColdStartV13.RegSpaceJointContinuity

/-!
# Exact true posterior force in the normalized continuum row bound
-/

namespace ColdStartV13.RegSpaceVolterraEuclidean

open Filter Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.GibbsCurvature ColdStartV13.HeatMomentJoint
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowFiniteRecurrence ColdStartV13.ImplicitRowLeastBudget
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowPathOrderTerms ColdStartV13.ImplicitRowVolterraEuclidean
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceJointContinuity
open ColdStartV13.RegSpaceEuclideanCaps
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open scoped ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def normalizedPathForce (U : V ι→ℝ) (a : NNReal) (h : ℝ)
    (r : C(UnitInterval,ℝ)) (t : ℝ) (y : V ι) : V ι :=
  h⁻¹ • posteriorForce (scaledPotential U a) (extend r t) (h•y)

set_option maxHeartbeats 1200000 in
/-- The actual analytic positive-width posterior, not an abstract
multilinear force bound, drives the normalized continuum
H=aI estimate. The analytic path equations are the exact
Volterra equations of this one-component prefix specialization. -/
theorem normalized_actual_posterior_volterra_rows {U : V ι→ℝ} {κ : ℝ} {a : NNReal} {h : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hh : 0<h)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (r : C(UnitInterval,ℝ)) (hr : ∀ t,h≤r t) (hr1 : ∀ t,r t≤1)
    (A : ℝ→ℝ) (hA : IntegrableOn A (Icc 0 1) volume)
    (Y d Q : V ι→C(UnitInterval,V ι))
    (hY : ContDiff ℝ ω Y) (hd : ContDiff ℝ ω d) (hQ : ContDiff ℝ ω Q)
    (hEq : ∀ y,Y y-d y=prefixCLM A hA (Q y))
    (hFQ : ∀ y t,extendFamily Q y t=normalizedPathForce U a h r t (extendFamily Y y t))
    (D : ℝ→V ι→L[ℝ]V ι) (z : ℝ→V ι) (hD : ∀ t,‖D t‖≤1)
    (hAff : ∀ y t,extendFamily d y t=D t y+z t)
    (x : V ι) {L : ℝ} (hL : 0≤L) (hα : (a:ℝ)*L≤1/8)
    (hMass : (∫ s in Icc (0:ℝ) 1,|A s|)≤L)
    {k : ℕ} (hk' : 0<k) :
    ((a:ℝ)*L)*(8:ℝ)^k ∈ budgetSet (rowTensor (extendFamily Y) (extendFamily d) x k)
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
  have hp (n : ℕ) : Continuous (fun t=>jet (f t) (extendFamily Y x t) n) := by
    let T := fun t : ℝ=>(extend r t,h•extendFamily Y x t)
    have hT : Continuous T :=
      (extend r).continuous.prodMk ((extend (Y x)).continuous.const_smul h)
    have hC := (posteriorForce_jet_joint_continuousOn F hZ n).comp_continuous hT
      (fun t=>hh.trans_le (hrLo t))
    have hf' (t : ℝ) : f t=rescale h⁻¹ h (posteriorForce F (extend r t)) 0 := by
      funext y
      simp [f,normalizedPathForce,F,rescale]
    simp_rw [hf',jet_rescale _ (hpc _),zero_add]
    exact hC.const_smul (h⁻¹*h^n)
  apply actual_volterra_euclidean_rows A hA f Y d Q hY hd hQ hfc hEq hFQ
    D z hD hAff x ha'.le hL hα hMass hp _ hk'
  intro j n hn
  exact normalized_posteriorForce_euclidean_caps hk ha hh (hrLo j) (hrHi j)
    hsc hdU hLip x₀ hmode (extendFamily Y x j) hn

end
end ColdStartV13.RegSpaceVolterraEuclidean
