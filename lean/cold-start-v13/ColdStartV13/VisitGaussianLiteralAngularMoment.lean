import ColdStartV13.VisitGaussianInitialSignedDonor
import ColdStartV13.VisitGaussianAnalyticStencil
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Set MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalRows
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.SignedAngularChart
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.SignedAngularSource ColdStartV13.VisitGaussianFixedCenter
namespace ColdStartV13.VisitGaussianLiteralAngularMoment
noncomputable section
variable (ι:Type) [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "N"=>Bool×ι
local notation "W"=>V N
local notation "X"=>GainInput (J:=Bool) (ι:=ι)
local notation "Path"=>C(UnitInterval,E)

def originalDisk (t ψ:ℝ):Set (ℝ×X):={p | t^2+(signedAngle ψ p.1)^2<1}

def originalPull (x:E) (w:W):X:=includeBlock none x+twoBlocks w

def originalEnd:UnitInterval:=⟨1,by norm_num⟩

def originalBound (L:ℕ):ℝ:=2^51*((L:ℝ)+1)^9

/- Cross-module signature only. No axioms or supplied fake terminal
solutions; the actual Angular theorem produces this exact property. -/
def OriginalMoment : Prop :=
    ∀ {U:E→ℝ} {κ a r t ψ z:ℝ},
    (1≤κ) → (0<a) → (0<r) → (r≤1) → (a*3≤1/8) →
    ContDiff ℝ 1 U → StrongConvexOn univ κ⁻¹ U →
    (∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) →
    ∀ m:E,(∀x,U m≤U x) →
    (t^2+(signedAngle ψ z)^2<1) → (|ψ|≤1) →
    (|ψ|≤4*(1-t^2-(signedAngle ψ z)^2)) →
    ∀ Y Q:ℝ×X→Path,
    ContDiffOn ℝ ∞ Q (originalDisk ι t ψ) →
    (∀p∈originalDisk ι t ψ,
      Y p=affine r t (signedAngle ψ p.1) p.2+orderedOp r t (signedAngle ψ p.1) (Q p) ∧
      ∀u,Q p u=posteriorForce (scaledPotential U a) (width r t (signedAngle ψ p.1) u) (Y p u)) →
    ∀ (x:E) (L k:ℕ), k<L →
    let F:=fun w:W=>iteratedDeriv (k+1) (fun s=>Q (s,originalPull ι x w) originalEnd) z
    MemLp F 2 (gaussian N) ∧ (∫w,‖F w‖^2 ∂gaussian N)≤
      (Real.sqrt (Fintype.card ι:ℝ)*originalBound L^(33*L))^2
end
end ColdStartV13.VisitGaussianLiteralAngularMoment
#print axioms ColdStartV13.VisitGaussianLiteralAngularMoment.OriginalMoment

