import ColdStartV13.RegSpaceVolterraPhysical
import ColdStartV13.RegSpaceVolterraAnalytic

/-!
# Actual existence and physical jet estimates for posterior Volterra rows

This verifies the positive-width, H=aI, single scalar-prefix
continuum specialization of Appendix A. The general anisotropic
multi-leg readout and gain-equation instantiation are separate.
-/

namespace ColdStartV13.V13ContinuumEuclidean

open Filter Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.GibbsCurvature ColdStartV13.V13PosteriorForce
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowPathOrderTerms
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowFiniteRecurrence ColdStartV13.ImplicitRowLeastBudget
open ColdStartV13.RegSpaceVolterraAnalytic ColdStartV13.RegSpaceVolterraPhysical
open ColdStartV13.RegSpacePathForces ColdStartV13.RegSpaceForceIdentity
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open scoped ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1300000 in
/-- The actual posterior Volterra solution exists and is analytic;
every physical normalized displacement jet has the exact
Appendix A (aL(8b)^k h^{1-k}) coefficient bound with H=aI. -/
theorem posterior_volterra_solution_and_budget {U : V ι→ℝ} {κ : ℝ} {a : NNReal} {h b : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hh : 0<h) (hb : 0<b)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (r : C(UnitInterval,ℝ)) (hr : ∀ t,h≤r t) (hr1 : ∀ t,r t≤1)
    (A : ℝ→ℝ) (hA : IntegrableOn A (Icc 0 1) volume)
    (D : V ι→L[ℝ]C(UnitInterval,V ι)) (z : C(UnitInterval,V ι)) (hD : ‖D‖≤b)
    {L : NNReal} (hα : (a:ℝ)*(L:ℝ)≤1/8)
    (hMass : (∫ s in Icc (0:ℝ) 1,|A s|)≤(L:ℝ)) :
    let d := fun y=>D y+z
    ∃ Y : V ι→C(UnitInterval,V ι), ContDiff ℝ ω Y ∧
      (∀ y t, Y y t-d y t = ∫ s in Icc 0 (t:ℝ),
        A s • posteriorForce (scaledPotential U a) (extend r s) (extendFamily Y y s)) ∧
      ∀ x (k : ℕ),0<k →
        ((a:ℝ)*(L:ℝ))*(8*b)^k*h/h^k ∈
          budgetSet (rowTensor (extendFamily Y) (extendFamily d) x k) (fun _ w=>Real.sqrt (energy w)) := by
  intro d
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
    scaled_integrable ha' (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hdU.continuous x₀ hmode)
  let R : NNReal := ⟨h/2,by positivity⟩
  have hR : 0<R := (show (0:ℝ)<h/2 by positivity)
  have hRr (t : UnitInterval) : 2*(R:ℝ)≤r t := by
    change 2*(h/2)≤r t
    rw [show 2*(h/2)=h by ring]
    exact hr t
  have hrpos (t : UnitInterval) : 0<r t := hh.trans_le (hr t)
  have hd : ContDiff ℝ ω d := D.contDiff.add contDiff_const
  obtain ⟨Y,hY,hE,_⟩ := actual_posterior_volterra_solution F ha hF hCV hLF hZ r hrpos
    hR hRr A hA hMass hα d hd
  let Q : V ι→C(UnitInterval,V ι) := pathForce F hZ r hrpos ∘ Y
  have hQc : ContDiff ℝ ω Q := by
    apply ContDiff.comp _ hY
    apply contDiff_iff_contDiffAt.mpr
    intro v
    exact (pathForce_analytic F ha hF hCV hLF hZ r hrpos hR hRr v).contDiffAt
  have hQe (y t) : extendFamily Q y t = posteriorForce F (extend r t) (extendFamily Y y t) := rfl
  have hEq (y : V ι) : Y y-d y=prefixCLM A hA (Q y) := by
    ext1 t
    exact hE y t
  let Dt := fun t : ℝ=>
    (ContinuousMap.evalCLM ℝ (projIcc (0:ℝ) 1 zero_le_one t)).comp D
  have ht (t : ℝ) : ‖Dt t‖≤b := by
    apply ContinuousLinearMap.opNorm_le_bound _ hb.le
    intro v
    exact (((D v).norm_coe_le_norm (projIcc (0:ℝ) 1 zero_le_one t)).trans
      (D.le_opNorm v)).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  refine ⟨Y,hY,?_ ,?_⟩
  · intro y t
    refine (hE y t).trans ?_
    apply setIntegral_congr_fun measurableSet_Icc
    intro s _
    exact congrArg (fun v : V ι=>A s • v) (hQe y s)
  · intro x k hk'
    exact actual_posterior_volterra_physical_rows hk ha hh hb hsc hdU hLip x₀ hmode
      r hr hr1 A hA Y d Q hY hd hQc hEq hQe Dt (extend z) ht (fun _ _=>rfl)
      x L.coe_nonneg hα hMass hk'

end
end ColdStartV13.V13ContinuumEuclidean
