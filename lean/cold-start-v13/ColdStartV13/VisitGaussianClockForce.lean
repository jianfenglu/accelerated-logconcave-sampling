import ColdStartV13.VisitGaussianClockData
import ColdStartV13.VisitGaussianForceMatrix
import ColdStartV13.V13SignedAngularOriginalReadoutPrice
import ColdStartV13.V13SignedAngularActualReadoutPrice
import ColdStartV13.V13SignedAngularRadiusCancellation
import ColdStartV13.V13SignedAngularInversePrice
import ColdStartV13.V13GainPhysicalSolution
open Set Filter Finset MeasureTheory
open scoped Topology NNReal ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel
open ColdStartV13.ImplicitRowPathOrderTerms ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowGainNorm
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.RegSpacePathForces ColdStartV13.SignedAngularActualReadoutPrice
open ColdStartV13.SignedAngularRadiusCancellation ColdStartV13.RegSpaceGainAffineBudget
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalSolution ColdStartV13.V13GainPhysicalRows
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularChart ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.GainFieldLipschitz ColdStartV13.GainActualForwardClock ColdStartV13.CurvatureBridge
open ColdStartV13.VisitGaussianSignedRows ColdStartV13.VisitGaussianForceMatrix
open ColdStartV13.VisitGaussianPhysicalInverse ColdStartV13.ClockMatrixInverse ColdStartV13.VisitGaussianInverseSlots
open private ColdStartV13.VisitGaussianPhysicalInverse.entries_smooth from ColdStartV13.VisitGaussianPhysicalInverse
open ColdStartV13.VisitGaussianPhysicalB ColdStartV13.VisitGaussianClockKernel ColdStartV13.VisitGaussianFixedBudget
open ColdStartV13.VisitGaussianFixedCenter ColdStartV13.VisitGaussianPhysicalAxisJets
open ColdStartV13.VisitGaussianCarriedOperator ColdStartV13.VisitGaussianTensorSplits
open ColdStartV13.VisitGaussianNoiseCut ColdStartV13.VisitGaussianClockPowers ColdStartV13.VisitGaussianOperator
open ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianOutputPrice ColdStartV13.VisitGaussianCutAction
open ColdStartV13.VisitGaussianClockData ColdStartV13.VisitAllGaussianEnergy ColdStartV13.VisitGaussianMultiplier
open ColdStartV13.ClockFittedAllSlots ColdStartV13.GaussianSobolevGrowth
namespace ColdStartV13.VisitGaussianClockForce
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)
local notation "W" => V (Bool×ι)





theorem scale_budget {α:Type} [Fintype α] (G:α→W→ℝ) (hG:∀ i,Good (G i)) (c ρ Λ M:ℝ) (n:ℕ)
    (H:Budget ρ Λ n M G):Budget ρ Λ n (c^2*M) (fun i z=>c*G i z):=by
  intro p hp
  have e (d:Fin p→Bool×ι) (i:α):price (scaledDerivatives ρ (List.ofFn d) (fun z=>c*G i z))=c^2*price (scaledDerivatives ρ (List.ofFn d) (G i)):=by
    rw [scale_jet ρ c _ (hG i).smooth];unfold price;simp only [mul_pow,integral_const_mul]
  unfold familyEnergy
  simp_rw [e,←mul_sum]
  apply (mul_le_mul_of_nonneg_left (H p hp) (sq_nonneg c)).trans_eq;ring

def read (Q:X→Path) (out:Option Bool) (p:ℝ) (x:E) (b:Option Bool×ι) (z:W):ℝ:=
  field Q out p (includeBlock none x+twoBlocks z) b

theorem read_data {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hd:t^2+θ^2<1)
    (Y Q:X→Path)
    (hY:∀p,Y p=affine r t θ p+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u)) (out:Option Bool) (p:ℝ) (x:E) (L N:ℕ) (Λ ρ:ℝ) (hΛ:0<Λ)
    (hρ:0<ρ) (hle:ρ≤Real.sqrt (1-t^2-θ^2)) (hN:N≤2*L) (hΛN:2*(N:ℝ)*(128*(2*(L:ℝ)+1))≤Λ) (b:Option Bool×ι):
    let f:=read Q out p x b
    ContDiff ℝ ∞ f ∧ (∀i,Good (grad ρ f i)) ∧ Budget ρ Λ N ((ρ*a*r)^2*((2*(128*(2*(L:ℝ)+1)))^2)) (grad ρ f):=by
  intro f
  let i₀:=(Function.Embedding.refl (Option Bool×ι))
  let T:=restricted (normalizedB a r Q out p) x i₀ twoCoordinates
  have H:=noise_B hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hd Y Q hY hQ out p x L N Λ ρ hΛ hρ hle hN hΛN
  have hT(i):Good (T b i):=H.1 b i
  have hQ₀:ContDiff ℝ ω Q:=(original_analytic hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hd Y Q hY hQ).2
  let E₀:Path→L[ℝ]E:=ContinuousMap.evalCLM ℝ (projIcc (0:ℝ) 1 zero_le_one p)
  have hdF:ContDiff ℝ ∞ (field Q out p):=(includeBlock out).contDiff.comp (E₀.contDiff.comp (hQ₀.of_le (by simp)))
  let F:=field Q out p
  let A:=fun z:W=>includeBlock none x+twoBlocks z
  let br:X→L[ℝ]ℝ:=EuclideanSpace.proj b
  have hA:ContDiff ℝ ∞ A:=contDiff_const.add (twoBlocks (ι:=ι)).contDiff
  have hf:ContDiff ℝ ∞ f:=br.contDiff.comp (hdF.comp hA)
  have he:grad ρ f=fun i z=>(ρ*a*r)*T b i z:=by
    funext i z
    have ha':HasFDerivAt A twoBlocks z:=(twoBlocks (ι:=ι)).hasFDerivAt.const_add _
    have hff:=br.hasFDerivAt.comp z (((hdF.differentiable (by simp) (A z)).hasFDerivAt).comp z ha')
    change ρ*fderiv ℝ f z (basisDir i)=(ρ*a*r)*(((a*r)⁻¹ • fderiv ℝ F (A z)) (basisDir (twoCoordinates i)) b)
    change HasFDerivAt f _ z at hff
    rw [hff.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,twoBlocks_basis]
    change ρ*(fderiv ℝ F (A z) (basisDir (twoCoordinates i))) b=_
    simp only [_root_.smul_apply,PiLp.smul_apply,smul_eq_mul,mul_inv_rev]
    field_simp
  rw [he]
  exact ⟨hf,fun i=>(good_const _).times (hT i),scale_budget _ hT _ _ _ _ _ (H.2 b)⟩
end
end ColdStartV13.VisitGaussianClockForce
#print axioms ColdStartV13.VisitGaussianClockForce.read_data
