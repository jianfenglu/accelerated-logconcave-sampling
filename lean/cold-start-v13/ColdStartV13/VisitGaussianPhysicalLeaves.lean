import ColdStartV13.VisitGaussianFixedBudget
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
namespace ColdStartV13.VisitGaussianPhysicalLeaves
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)
local notation "W" => V (Bool×ι)



/-- The exact randomly tested spatial induction base on the original Gaussian
tape, uniformly on centers. No Gaussian factor is placed on the center. -/
def Leaf (ρ Λ K:ℝ) (A:Mat (Option Bool×ι)) (x:E) (j s:ℕ):Prop:=
  ∀ (α β:Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (e:(Fin j⊕Ends)≃β⊕α),
    let H:=cut e (bank ρ (matrixField A) j)
    Complete ρ Λ s 0 (K*(j.factorial:ℝ)*Λ^j) (fun i k (z:W)=>H i k (includeBlock none x+twoBlocks z))

theorem leaf_of_banks {ρ R₀ C B Λ:ℝ} (hρ:0≤ρ) (hR:0<R₀) (hle:ρ≤R₀) (hC:0<C) (hB:0<B) (hΛ:0<Λ)
    (A:Mat (Option Bool×ι)) (hA:Smooth A) (x:E) (j s N:ℕ)
    (hs:2*(s:ℝ)*B≤Λ) (hBΛ:B≤Λ) (hjs:j+s≤N)
    (H:∀ w n,n≤N→Split (jetMatrix R₀ w A n) (C*B^n)):Leaf ρ Λ (2*C) A x j s:=by
  intro α β _ _ _ _ _ _ e
  have h:=budget hρ hR hle hC hB hΛ A hA x j s N e hs hBΛ hjs H
  simpa only [mul_assoc] using h

/-- Real signed normalized B=(ar)⁻¹DQ at each prefix of a solved tape,
for every derivative index and arbitrary random test. Freezing below the
intrinsic radius includes every earlier prefix as well as the clock scale. -/
theorem gain {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hd:t^2+θ^2<1)
    (Y Q:X→Path)
    (hY:∀p,Y p=affine r t θ p+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u)) (out:Option Bool) (p:ℝ) (x:E) (L j s:ℕ) (Λ ρ:ℝ)
    (hρ:0≤ρ) (hle:ρ≤Real.sqrt (1-t^2-θ^2)) (hjs:j+s≤2*L)
    (hs:2*(s:ℝ)*(128*(2*(L:ℝ)+1))≤Λ) (hb:128*(2*(L:ℝ)+1)≤Λ):
    Leaf ρ Λ (2*(128*(2*(L:ℝ)+1))) (normalizedB a r Q out p) x j s:=by
  let B:=128*(2*(L:ℝ)+1)
  have hB:0<B:=by dsimp [B];positivity
  have H:=physical_B hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hd Y Q hY hQ out p L
  apply leaf_of_banks hρ (Real.sqrt_pos.mpr (by linarith)) hle hB hB (hB.trans_le hb)
    _ H.1 x j s (2*L) hs hb hjs
  intro w n hn
  simpa only [pow_succ'] using H.2 w n hn

/-- Genuine augmented clock matrix 𝒦/ρ², at every original horizontal
endpoint with its true inverse source Jacobian and the graded angular speed. -/
theorem clock {U:E→ℝ} {κ a r s:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (hs:0<s) (hs1:s<1) (hSmall:a*(r*s)^2≤1/8)
    (S:(E×E)→ℝ→E) (hS:∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (x:E) (φ:E≃E) (hφ:∀ w,φ w=S (x,w) s) (N:ℕ) (δ:ℝ) (ha1:a≤1) (grade:|δ| *a*r≤(Real.sqrt (1-s^2)/2)^2) (j k:ℕ) (Λ:ℝ)
    (hjk:j+k≤N) (hkΛ:2*(k:ℝ)*(2048*((N:ℝ)+1)^2)≤Λ) (hb:2048*((N:ℝ)+1)^2≤Λ):
    Leaf (Real.sqrt (1-s^2)/2) Λ 192 (entries (clockMatrix S x s δ φ)) x j k:=by
  have H:=actual_clock_kernel hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x φ hφ N δ ha1 grade
  have hh:0<1-s^2:=by nlinarith only [mul_pos (sub_pos.mpr hs1) (show 0<1+s by linarith)]
  have hR:0<Real.sqrt (1-s^2)/2:=by positivity
  have hB:0<2048*((N:ℝ)+1)^2:=by positivity
  have h:=leaf_of_banks hR.le hR (le_refl _) (by norm_num:0<(96:ℝ)) hB (hB.trans_le hb)
    _ (ColdStartV13.VisitGaussianPhysicalInverse.entries_smooth _ H.1) x j k N hkΛ hb hjk H.2
  norm_num at h;exact h
end
end ColdStartV13.VisitGaussianPhysicalLeaves
#print axioms ColdStartV13.VisitGaussianPhysicalLeaves.gain
#print axioms ColdStartV13.VisitGaussianPhysicalLeaves.clock
