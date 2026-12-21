import ColdStartV13.VisitGaussianClockIdent
import ColdStartV13.VisitGaussianClockRMS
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
open ColdStartV13.VisitGaussianClockForce ColdStartV13.VisitGaussianClockOrbit ColdStartV13.VisitGaussianClockLie
open ColdStartV13.VisitGaussianClockIdent ColdStartV13.VisitGaussianClockPairLaw ColdStartV13.SignedAngularProductDiv
open ColdStartV13.GainSkewScalar ColdStartV13.VisitFreshSkewOrbit ColdStartV13.VisitGaussianClockRMS
namespace ColdStartV13.VisitGaussianTrueClockRMS
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)
local notation "W" => V (Bool×ι)







/-- Actual local ODE, chosen jointly with its scalar chart, on the original
two independent Gaussian inputs. No unknown clock, pushforward, divergence,
higher-derivative bound, or regularity assumption on the solved force rows. -/
theorem actual {U:E→ℝ} {κ a r s t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (hs:0<s) (hs1:s<1) (hSmall:a*(r*s)^2≤1/8)
    (x:E) (N:ℕ) (δ:ℝ) (ha1:a≤1) (grade:|δ| *a*r≤(Real.sqrt (1-s^2)/2)^2)
    (hsm:a*3≤1/8) (hd:t^2+θ^2<1) (Y Q:X→Path)
    (hY:∀p,Y p=affine r t θ p+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u))
    (xgain:E) (out:Option Bool) (p:ℝ) (b:Option Bool×ι) (L n:ℕ) (Λ:ℝ)
    (hΛ:1≤Λ) (hΛ₀:(N:ℝ)≤Λ) (hn:2*n+1≤N) (hN:N≤2*L)
    (hΛK:2*(N:ℝ)*(2048*((N:ℝ)+1)^2)≤Λ)
    (hΛB:2*(N:ℝ)*(128*(2*(L:ℝ)+1))≤Λ)
    (hradii:Real.sqrt (1-s^2)/2≤Real.sqrt (1-t^2-θ^2)):
    let F:=scaledPotential U a
    let μ:=gibbs F
    let ρ:=Real.sqrt (1-s^2)/2
    ∃ S:(E×E)→ℝ→E, ∃ φ:E≃E,
      (∀w,φ w=S (x,w) s) ∧ (∀ p,S p 0=p.2 ∧ ∀ v∈Icc 0 s,HasDerivWithinAt (S p)
        (-r • axisForce μ F r p.1 v (S p v)) (Icc 0 s) v) ∧
      let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>S (y,w) s) x))
      let V:=fun p:E×E=>δ • (M p.1 p.2,meanForce μ F r x-axisForce μ F r x s (φ p.1))
      ∃ Ψ:ℝ→(E×E)→E×E,(∀ z,Ψ 0 z=z) ∧
        ∀u∈Icc (0:ℝ) 1,(∀ z,HasDerivAt (fun t=>Ψ t z) (V (Ψ u z)) u) ∧
        let D:=fun z=>iteratedDerivWithin (n+1) (fun t=>read Q out p xgain b (join (Ψ t z))) (Icc 0 1) u
        MemLp D 2 (γ₂ ι) ∧ (∫z,(D z)^2 ∂γ₂ ι)≤
        (16*Λ^4*192^2)^n*(16*Λ^2*192^2*((ρ*a*r)^2*((2*(128*(2*(L:ℝ)+1)))^2))):=by
  intro F μ ρ
  obtain ⟨S,φ,hφ,hS,hφc,hV,hstat,Ψ,h₀,hΨc,hΨ⟩:=physical_orbit hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x δ
  let bfield:=fun w:E=>meanForce μ F r x-axisForce μ F r x s (φ w)
  let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>S (y,w) s) x))
  let V:=fun z:E×E=>δ • (M z.1 z.2,bfield z.1)
  let K:=restricted (entries (clockMatrix S x s δ φ)) x twoCoordinates twoCoordinates
  have hp(u)(hu:u∈Icc (0:ℝ) 1):MeasurePreserving (Ψ u) (γ₂ ι) (γ₂ ι):=⟨(hΨ u hu).2.1.continuous.measurable,(hΨ u hu).1⟩
  have hdψ(u)(hu:u∈Icc (0:ℝ) 1)(z):HasDerivAt (fun t=>Ψ t z) (V (Ψ u z)) u:=((hΨ u hu).2.2 z).1
  have hh:0<1-s^2:=by nlinarith only [mul_pos (sub_pos.mpr hs1) (show 0<1+s by linarith)]
  have hρ:0<ρ:=by dsimp [ρ];positivity
  have HK:=selected_velocity S x s δ φ bfield hρ hV hstat
  have HC:=conjugate ρ K V HK.2 Ψ hp hdψ
  let P:=fun t z=>join (Ψ t (cut z))
  refine ⟨S,φ,hφ,hS,Ψ,h₀,fun u hu=>⟨hdψ u hu,?_⟩⟩
  have H:=rms hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x φ hφ N δ ha1 grade hsm hd Y Q hY hQ xgain out p b L n Λ hΛ hΛ₀ hn hN hΛK hΛB hradii P HK.1 HC.1 HC.2 u hu
  let T:=fun z:W=>iteratedDerivWithin (n+1) (fun t=>read Q out p xgain b (P t z)) (Icc 0 1) u
  let D:=fun z:E×E=>iteratedDerivWithin (n+1) (fun t=>read Q out p xgain b (join (Ψ t z))) (Icc 0 1) u
  have e:D=T ∘ join:=by funext z;simp only [D,T,P,Function.comp_apply,cut_join]
  change MemLp D 2 _ ∧ _;rw [e]
  refine ⟨H.1.comp_measurePreserving join_pres,?_⟩
  have hmap:(γ₂ ι).map (join (ι:=ι))=gaussian (Bool×ι):=join_pres.map_eq
  have hm:AEStronglyMeasurable (fun z=>(T z)^2) ((γ₂ ι).map join):=by
    rw [hmap]
    have hT:AEStronglyMeasurable T (gaussian (Bool×ι)):=H.1.aestronglyMeasurable
    exact hT.pow 2
  have I:=integral_map join_pres.measurable.aemeasurable hm
  rw [hmap] at I
  change (∫ z,(D z)^2 ∂γ₂ ι)≤_
  rw [e]
  exact I.symm.le.trans H.2
end
end ColdStartV13.VisitGaussianTrueClockRMS
#print axioms ColdStartV13.VisitGaussianTrueClockRMS.actual
