import ColdStartV13.VisitGaussianClockLie
import ColdStartV13.V13SignedAngularSkewRule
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
open ColdStartV13.VisitGaussianClockData ColdStartV13.SignedAngularSkewRule
open ColdStartV13.GaussianSobolevGrowth ColdStartV13.VisitAllGaussianEnergy
open private ColdStartV13.GaussianSobolevGrowth.partial_const_mul from ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.VisitGaussianClockLie
namespace ColdStartV13.VisitGaussianClockOrbit
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)
local notation "W" => V (Bool×ι)






/-- The n+1st classical derivative, including at endpoints, of a stationary
autonomous skew readout has this full Gaussian second moment in the original
initial Gaussian, not merely a symbolic Lie-word price. -/
theorem actual_orbit_price {ρ Λ C M:ℝ} (hρ:ρ^2≤1) (hΛ:1≤Λ) (hM:0≤M)
    (K:ColdStartV13.VisitGaussianClockPowers.Matrix ι) (hK:∀ i j,Good (K i j))
    (hsk:∀ i j z,K i j z= -K j i z)
    (f:E→ℝ) (hf:ContDiff ℝ ∞ f) (hG:∀ i,Good (grad ρ f i)) (N:ℕ) (hN:(N:ℝ)≤Λ)
    (hOp:∀ s≤N,Operator ρ Λ s 0 C K) (hI:Budget ρ Λ N M (grad ρ f))
    (Ψ:ℝ→E→E) (hflow:∀ u∈Icc (0:ℝ) 1,∀ z,HasDerivWithinAt (fun t=>Ψ t z) (vel ρ K (Ψ u z)) (Icc 0 1) u)
    (hpres:∀u∈Icc (0:ℝ) 1,MeasurePreserving (Ψ u) (gaussian ι) (gaussian ι))
    (n:ℕ) (hn:2*n+1≤N) (u:ℝ) (hu:u∈Icc (0:ℝ) 1):
    let D:=fun z=>iteratedDerivWithin (n+1) (fun t=>f (Ψ t z)) (Icc 0 1) u
    MemLp D 2 (gaussian ι) ∧ (∫ z,(D z)^2 ∂gaussian ι)≤(16*Λ^4*C^2)^n*(16*Λ^2*C^2*M):=by
  intro D
  let P:=powers ρ K (grad ρ f) n
  have hg:Good P:=powers_good ρ K hK _ hG n
  have he:D=P ∘ Ψ u:=funext (fun z=>orbit ρ K hK hsk f hf hG _ (fun t ht=>hflow t ht z) n u hu)
  rw [he]
  refine ⟨hg.memSq.comp_measurePreserving (hpres u hu),?_⟩
  have h:=iterated hρ hΛ hM K hK _ hG N hN hOp hI n 0 (by omega) 0 (by omega)
  have hprice:price P≤(16*Λ^4*C^2)^n*(16*Λ^2*C^2*M):=by simpa only [scalarEnergy,Fintype.sum_unique,List.ofFn_zero,scaledDerivatives,Nat.mul_zero,pow_zero,one_mul] using h
  have hmeas:AEStronglyMeasurable (fun z=>(P z)^2) (gaussian ι):=(hg.smooth.continuous.pow 2).aestronglyMeasurable
  have hm:AEStronglyMeasurable (fun z=>(P z)^2) ((gaussian ι).map (Ψ u)):=by rw [(hpres u hu).map_eq];exact hmeas
  have heq:=integral_map (hpres u hu).measurable.aemeasurable hm
  rw [(hpres u hu).map_eq] at heq
  exact heq.symm.le.trans hprice
end
end ColdStartV13.VisitGaussianClockOrbit
#print axioms ColdStartV13.VisitGaussianClockOrbit.actual_orbit_price
