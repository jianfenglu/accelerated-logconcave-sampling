import ColdStartV13.V13GainPhysicalRows
import ColdStartV13.RegSpaceGainAnalytic

/-!
# Existence and physical derivative control for the actual gain-center kernel

This connects the smooth continuum solution to its physical spatial
coefficient budgets in the isotropic H=aI specialization of Appendix A.
-/

namespace ColdStartV13.V13GainPhysicalSolution

open Finset Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.GibbsCurvature ColdStartV13.V13PosteriorForce
open ColdStartV13.ImplicitRowPathOrderTerms ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowLeastBudget
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.ImplicitRowGainKernel ColdStartV13.ImplicitRowGainNorm
open ColdStartV13.RegSpaceGainAffineBudget ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.RegSpacePathForces ColdStartV13.V13GainPhysicalRows
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open scoped ContDiff

noncomputable section
universe u
variable {J ι : Type u} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]

/-- Actual affine path with one center and all Gaussian gain blocks. -/
def gainAffinePath (R : ℝ) (g : J→C(UnitInterval,ℝ)) :
    GainInput (J:=J) (ι:=ι)→L[ℝ] C(UnitInterval,V ι) :=
  R • ((ContinuousLinearMap.const (R:=ℝ) UnitInterval).comp (projectBlock none)) +
    ∑ j, (pathScalarMul (R • g j)).comp ((ContinuousLinearMap.const (R:=ℝ) UnitInterval).comp
      (projectBlock (some j)))

omit [DecidableEq J] [DecidableEq ι] in
theorem gainAffinePath_apply (R : ℝ) (g : J→C(UnitInterval,ℝ))
    (v : GainInput (J:=J) (ι:=ι)) (t : UnitInterval) :
    gainAffinePath R g v t=scalarRead (gainAffineCoefficients R (fun j=>g j t)) v := by
  apply PiLp.ext
  intro i
  simp [gainAffinePath,scalarRead_apply,gainAffineCoefficients,Fintype.sum_option,
    PiLp.add_apply,PiLp.smul_apply,projectBlock_apply,pathScalarMul_eval,mul_assoc]

set_option maxHeartbeats 1500000 in
/-- The physical continuum row bounds belong to the actual smooth
gain-center solution, with all heterogeneous input slots and the same
signed kernel. No derivative regularity of the solution is assumed. -/
theorem gain_center_solution_and_budget {U : V ι→ℝ} {κ : ℝ} {a : NNReal} {R h : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hR : 0<R) (hh : 0<h)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (r : C(UnitInterval,ℝ)) (hr : ∀ t,h≤r t) (hr1 : ∀ t,r t≤1)
    (g : J→C(UnitInterval,ℝ)) (hg : ∀ t,energy (fun j=>g j t)≤1)
    (A : J→ℝ→ℝ) (hA : ∀ j,IntegrableOn (A j) (Icc 0 1) volume)
    {L : NNReal} (hα : (a:ℝ)*(L:ℝ)≤1/8)
    (hMass : (∑ j,‖-(R^2) • g j‖ * ∫ t in Icc (0:ℝ) 1,|A j t|)≤(L:ℝ)) :
    let d : GainInput (J:=J) (ι:=ι)→L[ℝ] C(UnitInterval,V ι) := gainAffinePath R g
    let w := fun j=>-(R^2) • g j
    ∃ Y : GainInput (J:=J) (ι:=ι)→C(UnitInterval,V ι), ContDiff ℝ ω Y ∧
      (∀ y i, extend (Y y-d y) i = ∫ s,gainKernel w A i s •
        posteriorForce (scaledPotential U a) (extend r s) (extend (Y y) s) ∂pathMeasure) ∧
      ∀ (out : Option J) x (k : ℕ),0<k →
        ((a:ℝ)*(L:ℝ))*(8*(2*R))^k*h/h^k ∈ budgetSet
          (rowTensor (fun y t=>includeBlock out (extend (Y y) t))
            (fun y t=>includeBlock out (extend (d y) t)) x k)
          (fun _ w=>Real.sqrt (energy w)) := by
  intro d w
  let F := scaledPotential U a
  have ha' : (0:ℝ)<a := ha
  have hLF := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hdU a hLip
  have hdF : Differentiable ℝ F :=
    hdU.comp (show Differentiable ℝ (fun x : V ι=>Real.sqrt (a:ℝ)•x) by fun_prop)
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.mpr ⟨hdF,hLF.continuous⟩
  have hSF : StrongConvexOn Set.univ ((a:ℝ)*κ⁻¹) F :=
    ColdStartV13.V13PosteriorForce.scaled_strongConvexOn ha'.le hsc
  have hCV : ConvexOn ℝ Set.univ F := strongConvexOn_zero.mp (hSF.mono (by positivity))
  have hZ : Integrable (fun z=>Real.exp (-F z)) volume :=
    scaled_integrable ha'
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hdU.continuous x₀ hmode)
  let p : NNReal := ⟨h/2,by positivity⟩
  have hp : 0<p := (show (0:ℝ)<h/2 by positivity)
  have hpr (t : UnitInterval) : 2*(p:ℝ)≤r t := by
    change 2*(h/2)≤r t
    linarith [hr t]
  have hrpos (t : UnitInterval) : 0<r t := hh.trans_le (hr t)
  let B := gainOperator (E:=V ι) w A hA
  have hB : ‖B‖₊≤L := by exact_mod_cast (gainOperator_norm_le (E:=V ι) w A hA).trans hMass
  have hb : L*(2*a)<1 := by
    have h : (L:ℝ)*(2*(a:ℝ))<1 := by nlinarith
    exact_mod_cast h
  obtain ⟨Y,hY,hEq⟩ := actual_path_solution F ha hF hCV hLF hZ r hrpos hp hpr B hB hb d
    d.contDiff
  let Q := pathForce F hZ r hrpos ∘ Y
  have hQ : ContDiff ℝ ω Q := by
    apply ContDiff.comp _ hY
    refine contDiff_iff_contDiffAt.mpr fun v=>?_
    exact (pathForce_analytic F ha hF hCV hLF hZ r hrpos hp hpr v).contDiffAt
  have hEq' (y) : Y y-d y=B (Q y) := sub_eq_iff_eq_add'.mpr (hEq y)
  refine ⟨Y,hY,?_,?_⟩
  · intro y i
    rw [hEq' y]
    change gainOperator w A hA (Q y) (projIcc (0:ℝ) 1 zero_le_one i)=_
    rw [gainOperator_kernel w A hA]
    rfl
  · intro out x k hk'
    exact actual_gain_center_physical_budget hk ha hR hh hsc hdU hLip x₀ hmode r hr hr1 g hg A hA
      Y d Q hY d.contDiff hQ hEq' (fun _ _=>rfl)
      (fun y t=>gainAffinePath_apply R g y (projIcc (0:ℝ) 1 zero_le_one t))
      out x L.coe_nonneg hα hMass hk'

end
end ColdStartV13.V13GainPhysicalSolution
