import ColdStartV13.V13SignedAngularTerminalHandoffBundle
import ColdStartV13.V13SignedAngularRawReadLiteralBundle
import ColdStartV13.V13SignedAngularGradePrimitivesBundle

section
-- Module fragment terminal_glue
open Set Finset MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.SignedAngularSmoothTapeRing ColdStartV13.SignedAngularPhysicalAtoms
open ColdStartV13.SignedAngularAtomReadouts ColdStartV13.SignedAngularBUpdateTape
open ColdStartV13.SignedAngularActualTerms ColdStartV13.SignedAngularTapeRealReadout
open ColdStartV13.SignedAngularPhysicalGradTape ColdStartV13.SignedAngularTrueOperators
open ColdStartV13.SignedAngularActualLeafBudget ColdStartV13.SignedAngularTerminalHandoff
open ColdStartV13.SignedAngularPhysicalExpressionGrade ColdStartV13.SignedAngularNumericGrade
open ColdStartV13.SignedAngularTwoLeg ColdStartV13.SignedAngularLegView
open ColdStartV13.SignedAngularActiveCommutator ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.SignedAngularSkewRule
namespace ColdStartV13.SignedAngularTerminalGlue
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "N"=>Bool×ι
local notation "W"=>V N
local notation "K"=>Option Bool×ι
local notation "X"=>V K
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "P"=>Path×Path
local notation "QPath"=>C(UnitInterval,E)

theorem endpoint_leg : legPoint (true:Bool) fullEnd=fullEnd:=by
  apply Subtype.ext
  norm_num [legPoint,fullEnd,secondLeg]

/-- The actual zeroth coefficient on all prefixes implies all terminal
ordinary signed derivatives. In particular there is no assumed time
jet, no assumed B update, and no assumed final Gaussian Sobolev bound. -/
theorem terminal_of_prefix_rows {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (r ρ z:ℝ) (hr:0≤r) (hr1:r≤1)
    (hρ:ρ^2≤1) (x:E) (hz:∀p:X,(z,p)∈chartDomain)
    (hSlice:∀p∈chartDomain,∀w:X,(p.1,w)∈chartDomain)
    (L k:ℕ) (hkl:k<L)
    (Q:ℝ×X→QPath) (hQ:ContDiffOn ℝ ∞ Q chartDomain) (gain tangent:(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain))
    (hI:∀p,IsUnit (actualA r gain (actualBField hS Q hQ) p))
    (hAtom:∀a,Vertex (real_readout hS z hz r ρ) (weight L) L x
      (operatorAtoms hS r (actualBField hS Q hQ) gain tangent hI a) 0 (atomBase L a))
    (hFirst:let a:=operatorAtoms hS r (actualBField hS Q hQ) gain tangent hI
      let U:=value a (liftedCLM (R:=P) chartDomain (prefixTape r)) (G hS ρ) (realAdjGrad hS ρ)
      ∀z b u,(∀p:X,(z,p)∈chartDomain)→∀(x:E)(w:W)(i:K),
        deriv (fun s=>qRead Q b u (s,pull x w) i) z=
        ρ^2*divergence (fun j v=>viewAt z U b u i (twoCoordinates j) (pull x v)) w):
    let U:=fun w:W=>iteratedDeriv (k+1) (fun t=>Q (t,pull x w) fullEnd) z
    MemLp U 2 (gaussian N) ∧ (∫w,‖U w‖^2 ∂gaussian N)≤
      (Real.sqrt (Fintype.card ι:ℝ)*bound L^(33*L))^2:=by
  intro U
  let B:=actualBField hS Q hQ
  let a:=operatorAtoms hS r B gain tangent hI
  let C:=value a (liftedCLM (R:=P) chartDomain (prefixTape r)) (G hS ρ) (realAdjGrad hS ρ)
  have hB:D (R:=P) hS ((1:ℝ),(0:X)) B=G hS ρ C:=
    physical_B_update hS Q hQ hSlice ρ C hFirst
  have hGeom:=actual_geometry hS r ρ B gain tangent hI hB
  let f:=fun p:ℝ×W=>Q (p.1,pull x p.2) fullEnd
  have hRow (p:ℝ×W) (hp:(p.1,pull x p.2)∈chartDomain) (j:ι):
      deriv (fun t=>f (t,p.2) j) p.1=
        ρ^2*noiseDiv univ (fun i w=>endpointRead C x j i (p.1,w)) p.2:=by
    have hs:=hSlice (p.1,pull x p.2) hp
    have H:=hFirst p.1 true fullEnd hs x p.2 (none,j)
    have hInc:(fun t=>qRead Q true fullEnd (t,pull x p.2) (none,j))=
        (fun t=>f (t,p.2) j):=by
      funext t
      simp [qRead,endpoint_leg,includeBlock_apply,f]
    have he(i:N)(w:W):
        viewAt p.1 C true fullEnd (none,j) (twoCoordinates i) (pull x w)=
          endpointRead C x j i (p.1,w):=
      (readEntry true fullEnd p.1 C (none,j) (twoCoordinates i) (pull x w)).symm
    rw [hInc] at H
    have hFun:(fun i w=>viewAt p.1 C true fullEnd (none,j) (twoCoordinates i) (pull x w))=
        (fun i w=>endpointRead C x j i (p.1,w)):=funext (fun i=>funext (he i))
    calc
      _ = ρ^2*divergence (fun i w=>viewAt p.1 C true fullEnd (none,j) (twoCoordinates i) (pull x w)) p.2 := H
      _ = _ := by rw [hFun]; simp [noiseDiv,divergence]
  have hD(w:W):ContDiffAt ℝ (k+1:ℕ) (fun t=>f (t,w)) z:=by
    let evalQ:QPath→L[ℝ]E:=ContinuousMap.evalCLM ℝ fullEnd
    have hQ₀:ContDiffAt ℝ (k+1:ℕ) Q (z,pull x w):=
      (hQ.contDiffAt (hS.mem_nhds (hz _))).of_le (by simp)
    have hline:ContDiffAt ℝ (k+1:ℕ) (fun t:ℝ=>(t,pull x w)) z:=
      contDiffAt_id.prodMk contDiffAt_const
    change ContDiffAt ℝ (k+1:ℕ) (fun t:ℝ=>evalQ (Q (t,pull x w))) z
    exact evalQ.contDiff.contDiffAt.comp z (hQ₀.comp z hline)
  exact terminal_rms hS r ρ z hr hr1 hρ x hz L k hkl a (actualA r gain B)
    (transposeField (actualA r gain B)) hGeom (atomBase L) (atomBase_pos L) hAtom f hRow hD

end
end ColdStartV13.SignedAngularTerminalGlue
#print axioms ColdStartV13.SignedAngularTerminalGlue.terminal_of_prefix_rows
end
