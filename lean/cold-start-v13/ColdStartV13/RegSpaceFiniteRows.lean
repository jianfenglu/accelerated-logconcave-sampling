import ColdStartV13.RegSpaceForceCaps
import ColdStartV13.RegSpaceHessianGram
import ColdStartV13.ImplicitRowPhysicalBlocks

/-!
# True posterior force instantiated in the finite physical row bound
-/

namespace ColdStartV13.RegSpaceFiniteRows

open Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.CumulantMajorant ColdStartV13.ForceTestedFrechet
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceForceCaps
open ColdStartV13.RegSpaceHessianGram ColdStartV13.V13PosteriorForce
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowLeastBudget
open ColdStartV13.ImplicitRowPhysicalBlocks
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open scoped ContDiff

noncomputable section
universe u

variable {B ι : Type u} {J : Type*}
  [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype J]

set_option maxHeartbeats 900000 in
/-- Exact finite source-version physical row estimate from the actual
posterior forces and the local Loewner row comparison. There is no
postulated Gram representation or primitive tensor estimate. -/
theorem finite_actual_posterior_rows
    {U : V ι→ℝ} {κ : ℝ} {a : NNReal}
    (hk : 1≤κ) (ha : 0<a) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hd : Differentiable ℝ U) (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (out : B) (A : J→J→ℝ) (Y : V (B×ι)→J→V ι) (η : J→B→ℝ) (z : J→V ι)
    (hY : ContDiff ℝ ω Y) (x : V (B×ι))
    {L h b : ℝ} (hL : 0≤L) (hsmall : (a:ℝ)*L≤1/8) (hh : 0<h) (hb : 0<b)
    (r : J→ℝ) (hr : ∀ j,h≤r j)
    (he : ∀ x i,Y x i-affineRead (η i) (z i) x =
      ∑ j,A i j • posteriorForce (scaledPotential U a) (r j) (Y x j))
    (hrow : ∀ i,∑ j,|A i j|≤L) (hη : ∀ j,energy (η j)≤b^2)
    (H : (ι→ℝ)→ℝ) (hH : ∀ w,0≤H w)
    (hLocal : ∀ i w,∑ j, |A i j| * observationHessian (scaledPotential U a) (r j) (Y x j)
      (WithLp.toLp 2 w) ≤ L*H w)
    {m : ℝ} (hm : 0<m)
    (hCoerc : ∀ w : B×ι→ℝ,m*Real.sqrt (energy w) ≤
      Real.sqrt (blockReference (fun w=>H w/(a:ℝ)) w))
    {n : ℕ} (hn : 0<n) :
    ((a:ℝ)*L)*(8*b)^n*h/h^n ∈ budgetSet
      (fun i=>padTensor (rowEmbedding out n)
        (mixedCoeff (jet (fun w=>Y w i-affineRead (η i) (z i) w) x n)))
      (fun _ w=>Real.sqrt (blockReference (fun w=>H w/(a:ℝ)) w)) := by
  let F := scaledPotential U a
  let f := fun j=>posteriorForce F (r j)
  let P := fun w=>H w/(a:ℝ)
  have ha' : (0:ℝ)<a := ha
  have hr' (j : J) : 0<r j := hh.trans_le (hr j)
  have hLF := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hd a hLip
  have hdF : Differentiable ℝ F :=
    hd.comp (show Differentiable ℝ (fun x : V ι=>Real.sqrt (a:ℝ)•x) by fun_prop)
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.mpr ⟨hdF,hLF.continuous⟩
  have hSF : StrongConvexOn Set.univ ((a:ℝ)*κ⁻¹) F :=
    ColdStartV13.V13PosteriorForce.scaled_strongConvexOn ha'.le hsc
  have hCV : ConvexOn ℝ Set.univ F := strongConvexOn_zero.mp (hSF.mono (by positivity))
  have hZ : Integrable (fun z=>Real.exp (-F z)) volume :=
    scaled_integrable ha' (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hd.continuous x₀ hmode)
  have hCont (j : J) : ContDiff ℝ ω (f j) :=
    posteriorForce_contDiff F ha hF hLF hZ (hr' j)
  choose G hG using fun j : J=>posterior_hessian_gram hk ha (hr' j) hsc hd hLip x₀ hmode (Y x j)
  have hGram (i : J) (w : ι→ℝ) : ∑ j, |A i j| * gramEnergy (G j) w ≤ L*P w := by
    simp only [hG,← mul_div_assoc,← sum_div,P]
    exact div_le_div_of_nonneg_right (hLocal i w) ha'.le
  have hForce (j : J) (k : ℕ) (hk' : 0<k) :
      allSplits (coeffTensor (jet (f j) (Y x j) k)) ((a:ℝ)*(2:ℝ)^k*r j/(r j)^k) ∧
      allTests (coeffTensor (jet (f j) (Y x j) k)) (fun _ w=>Real.sqrt (gramEnergy (G j) w))
        ((a:ℝ)*(2:ℝ)^k*r j/(r j)^k) := by
    constructor
    · exact posteriorForce_allSplits F ha hF hCV hLF hZ (hr' j) (Y x j) k
    · simpa only [hG,f,F] using v13_posteriorForce_allTests hk ha (hr' j) hsc hd hLip x₀ hmode (Y x j) hk'
  exact finite_physical_block_rows out A f Y η z hY hCont he x ha'.le hL hsmall hh hb r hr
    hrow hη G P (fun w=>div_nonneg (hH w) ha'.le) hGram hm hCoerc hForce hn

end
end ColdStartV13.RegSpaceFiniteRows
