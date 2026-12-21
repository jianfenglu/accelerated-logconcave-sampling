import ColdStartV13.V13SignedAngularRawReadLiteralBundle
import ColdStartV13.V13SignedAngularFixedLeavesBundle

section
-- Module fragment actual_column_identity
open Set Finset MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.GainPath ColdStartV13.GainCenterField ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowBlockLift ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularFlattenMaterial ColdStartV13.SignedAngularScheduleScale
open ColdStartV13.SignedAngularPairBochner ColdStartV13.SignedAngularTangentBank
open ColdStartV13.SignedAngularOriginalSkew ColdStartV13.SignedAngularPathRegularity
open ColdStartV13.SignedAngularCenterFactor ColdStartV13.SignedAngularPackedBridge
open ColdStartV13.SignedAngularGainGeometryRead ColdStartV13.SignedAngularAdjointPadding
open ColdStartV13.SignedAngularSmoothTapeRing ColdStartV13.SignedAngularInverseField
open ColdStartV13.SignedAngularPhysicalAtoms ColdStartV13.SignedAngularAtomReadouts
open ColdStartV13.SignedAngularActualTerms ColdStartV13.SignedAngularLocalizedAtoms
open ColdStartV13.SignedAngularTrueOperators ColdStartV13.SignedAngularPhysicalGradTape
open ColdStartV13.SignedAngularLiteralCoefficient ColdStartV13.SignedAngularActualForceJoin
open ColdStartV13.SignedAngularContiguousDonors ColdStartV13.SignedAngularPaddedPrefixTransport
open ColdStartV13.SignedAngularOriginalPrefixFactors ColdStartV13.SignedAngularFixedLeaves
open ColdStartV13.SignedAngularLegView ColdStartV13.SignedAngularTwoLeg
open ColdStartV13.SignedAngularAtomTape ColdStartV13.SignedAngularForwardTape
open ColdStartV13.SignedAngularBUpdateTape ColdStartV13.SignedAngularSkewNorm
namespace ColdStartV13.SignedAngularActualColumnIdentity
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "T"=>E×(E×E)
local notation "D"=>V (ι⊕ι)
local notation "X"=>V (Option Bool×ι)
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "P"=>Path×Path
local notation "QPath"=>C(UnitInterval,E)

open ColdStartV13.SignedAngularRawColumnIdentity

/-- A selected point of the typed expression gives the literal raw
normalized word. This step needs no force PDE or weighted estimate. -/
theorem literal_raw_value {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (r t ψ ρ:ℝ)
    (Q:ℝ×X→QPath) (hSmooth:ContDiffOn ℝ ∞ Q chartDomain)
    (hI:∀p,IsUnit (actualA r (gainField hS t ψ) (actualBField hS Q hSmooth) p))
    (v:ℝ×X) (hv:v∈chartDomain):
    let a₀:=operatorAtoms hS r (actualBField hS Q hSmooth) (gainField hS t ψ)
      (timeConstant (R:=P) (S:=chartDomain) (normalizedTangentTape ψ ρ)) hI
    value a₀ (liftedCLM (R:=P) chartDomain (prefixTape r)) (G hS ρ) (realAdjGrad hS ρ) v=
      rawCoefficient r t ψ ρ Q v:=by
  intro a₀
  let C:=value a₀ (liftedCLM (R:=P) chartDomain (prefixTape r)) (G hS ρ) (realAdjGrad hS ρ)
  change C v=_
  let B:=actualBField hS Q hSmooth
  let gain:=gainField hS t ψ
  let tangent:=timeConstant (R:=P) (S:=chartDomain) (normalizedTangentTape (ι:=ι) ψ ρ)
  have hQv:ContDiffAt ℝ 1 Q v:=(hSmooth.contDiffAt (hS.mem_nhds hv)).of_le (by simp)
  have hB:B v=rawForce Q v:=by
    change zeroOutside chartDomain (rawForce Q) v=_
    exact ite_eq_left hv
  have hGain:gain v=gainTape t ψ v.1:=by
    change zeroOutside (R:=P) chartDomain (fun w:ℝ×X=>gainTape (ι:=ι) t ψ w.1) v=_
    exact ite_eq_left hv
  have hJ:(inverse hS (actualA r gain B) hI) v=Ring.inverse (directTape r t ψ Q v):=by
    change Ring.inverse (actualA r gain B v)=_
    apply congrArg (Ring.inverse : P→P)
    rw [physical_forward r t ψ Q v hQv]
    change 1-prefixTape r (gain v*B v)=1-prefixTape r (gainTape t ψ v.1*rawForce Q v)
    rw [hGain,hB]
  have hC:C v=rawCoefficient r t ψ ρ Q v:=by
    have H:=evaluate hS r ρ B gain tangent hI v
    change C v=paddedCoefficient r (B v) ((inverse hS (actualA r gain B) hI) v)
      (pairedConst centerGate) (normalizedTangentTape (ι:=ι) ψ ρ) (gain v) at H
    rw [hB,hGain,hJ] at H
    exact H
  exact hC

set_option maxHeartbeats 1200000 in
/-- At every admissible canonical signed prefix the normalized
expression coefficient is literally the original manuscript BC
operator, after repacking the same Gaussian columns and freezing ρ.
No angular derivative, jet estimate or regularity of a reselected
solution is used as a premise. -/
theorem actual_columns {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  {U:E→ℝ} {κ a r t ψ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (m:E) (hmode:∀x,U m≤U x)
    (z ρ:ℝ) (hρ:ρ≠0) (hz:t^2+(signedAngle ψ z)^2<1)
    (Y Q:ℝ×X→QPath)
    (hY:∀q:X,Y (z,q)=affine r t (signedAngle ψ z) q+orderedOp r t (signedAngle ψ z) (Q (z,q)))
    (hQ:∀q:X,∀u,Q (z,q) u=posteriorForce (scaledPotential U a) (width r t (signedAngle ψ z) u) (Y (z,q) u))
    (hS:IsOpen chartDomain) (hSlice:∀w:X,(z,w)∈chartDomain) (hSmooth:ContDiffOn ℝ ∞ Q chartDomain)
    (hI:∀p,IsUnit (actualA r (gainField hS t ψ) (actualBField hS Q hSmooth) p))
    (x:E) (p:D) (b:Bool) (u:UnitInterval):
    let a₀:=operatorAtoms hS r (actualBField hS Q hSmooth) (gainField hS t ψ)
      (timeConstant (R:=P) (S:=chartDomain) (normalizedTangentTape ψ ρ)) hI
    let C:=value a₀ (liftedCLM (R:=P) chartDomain (prefixTape r)) (G hS ρ) (realAdjGrad hS ρ)
    let v:=(z,packL (x,split ι p))
    manuscriptColumn U a r t ψ (fun q:ℝ×T=>Q (q.1,packL q.2)) z x (legPoint b u:ℝ) p=
      ρ^2 • ((projectBlock (none:Option Bool)).comp
        ((readLegOp b u (C v)).comp originalNoisePad)):=by
  intro a₀ C v
  have hQc:ContDiff ℝ 2 (fun q:X=>Q (z,q)):=contDiff_iff_contDiffAt.mpr fun q=>
    ((hSmooth.contDiffAt (hS.mem_nhds (hSlice q))).of_le (by simp)).comp q
      (contDiffAt_const.prodMk contDiffAt_id)
  have hQv(w:X):ContDiffAt ℝ 1 Q (z,w):=(hSmooth.contDiffAt (hS.mem_nhds (hSlice w))).of_le (by simp)
  have hC:C v=rawCoefficient r t ψ ρ Q v:=
    literal_raw_value hS r t ψ ρ Q hSmooth hI v (hSlice v.2)
  rw [hC]
  exact raw_columns hk ha hr hr1 hU hsc hLip m hmode z ρ hρ hz Y Q hY hQ hQc hQv x p b u
end
end ColdStartV13.SignedAngularActualColumnIdentity
#print axioms ColdStartV13.SignedAngularActualColumnIdentity.literal_raw_value
#print axioms ColdStartV13.SignedAngularActualColumnIdentity.actual_columns
end
