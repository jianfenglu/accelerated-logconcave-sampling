import ColdStartV13.VisitGaussianNoiseCut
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
namespace ColdStartV13.VisitGaussianClockData
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)
local notation "W" => V (Bool×ι)




theorem row_budget {α β:Type} [Fintype α] [Fintype β] [DecidableEq α] {ρ Λ C:ℝ} (hΛ:0≤Λ)
    (T:α→β→W→ℝ) (N:ℕ) (H:Operator ρ Λ N 0 C T) (b:α):Budget ρ Λ N (C^2) (T b):=by
  have h:=H (basisField b) (fun i=>good_const _) 1 zero_le_one (basis_budget ρ Λ hΛ b _)
  have he:act T (basisField (ι:=Bool×ι) b)=T b:=by funext j z;simp [act,basisField,mul_ite]
  simpa only [he,mul_one] using h

theorem noise_K {U:E→ℝ} {κ a r s:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (hs:0<s) (hs1:s<1) (hSmall:a*(r*s)^2≤1/8)
    (S:(E×E)→ℝ→E) (hS:∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (x:E) (φ:E≃E) (hφ:∀ w,φ w=S (x,w) s) (N:ℕ) (δ:ℝ) (ha1:a≤1) (grade:|δ| *a*r≤(Real.sqrt (1-s^2)/2)^2) (Λ:ℝ) (hΛ:0<Λ)
    (hΛN:2*(N:ℝ)*(2048*((N:ℝ)+1)^2)≤Λ):
    let ρ:=Real.sqrt (1-s^2)/2
    let K:=restricted (entries (clockMatrix S x s δ φ)) x twoCoordinates twoCoordinates
    (∀ i j,Good (K i j)) ∧ ∀ k≤N,Operator ρ Λ k 0 192 K:=by
  intro ρ K
  have HH:=fun n=>actual_clock_kernel hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x φ hφ n δ ha1 grade
  have hh:0<1-s^2:=by nlinarith only [mul_pos (sub_pos.mpr hs1) (show 0<1+s by linarith)]
  have hrho:0<ρ:=by dsimp [ρ];positivity
  have hA:=ColdStartV13.VisitGaussianPhysicalInverse.entries_smooth _ (HH N).1
  refine ⟨noise_good _ hA x twoCoordinates twoCoordinates hrho (fun n=>96*(2048*((n:ℝ)+1)^2)^n) (fun n=>by positivity)
    (fun n y=>(HH n).2 y n le_rfl),fun k hk=>?_⟩
  have h:=noise_operator hΛ (by norm_num:0<(96:ℝ)) (by positivity:0<2048*((N:ℝ)+1)^2) _ hA x twoCoordinates twoCoordinates k
    (le_trans (by gcongr:2*(k:ℝ)*(2048*((N:ℝ)+1)^2)≤2*(N:ℝ)*(2048*((N:ℝ)+1)^2)) hΛN)
    (fun p hp y=>(HH N).2 y p (hp.trans hk))
  norm_num at h;exact h

theorem noise_B {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hd:t^2+θ^2<1)
    (Y Q:X→Path)
    (hY:∀p,Y p=affine r t θ p+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u)) (out:Option Bool) (p:ℝ) (x:E) (L N:ℕ) (Λ ρ:ℝ) (hΛ:0<Λ)
    (hρ:0<ρ) (hle:ρ≤Real.sqrt (1-t^2-θ^2)) (hN:N≤2*L) (hΛN:2*(N:ℝ)*(128*(2*(L:ℝ)+1))≤Λ):
    let T:=restricted (normalizedB a r Q out p) x (Function.Embedding.refl _) twoCoordinates
    (∀ i j,Good (T i j)) ∧ ∀ b,Budget ρ Λ N ((2*(128*(2*(L:ℝ)+1)))^2) (T b):=by
  intro T
  have HH:=fun n=>physical_B hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hd Y Q hY hQ out p n
  have hR:0<Real.sqrt (1-t^2-θ^2):=Real.sqrt_pos.mpr (by linarith)
  let A:=normalizedB a r Q out p
  have hA:Smooth A:=(HH L).1
  have sc (l:ℕ) (n:ℕ) (hn:n≤2*l) (y:X):Split (jetMatrix ρ y A n) ((128*(2*(l:ℝ)+1))^(n+1)):=
    shrink hρ.le hR hle (by positivity) _ hA y n ((HH l).2 y n hn)
  refine ⟨noise_good _ hA x _ _ hρ _ (fun n=>by positivity) (fun n=>sc n n (by omega)),fun b=>?_⟩
  apply row_budget hΛ.le _ _ _ b
  apply noise_operator hΛ (by positivity) (by positivity) A hA x _ _ N hΛN
  intro n hn y
  simpa only [pow_succ'] using sc L n (hn.trans hN) y
end
end ColdStartV13.VisitGaussianClockData
#print axioms ColdStartV13.VisitGaussianClockData.noise_K
#print axioms ColdStartV13.VisitGaussianClockData.noise_B
