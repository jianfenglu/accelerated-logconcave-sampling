import ColdStartV13.V13SignedAngularGeometryCoreBundle
import ColdStartV13.VisitGaussianTerminalPackedMoment

open Set
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.SignedAngularChart ColdStartV13.ImplicitRowVolterra
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalRows
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularPackedObservation ColdStartV13.SignedAngularPackedTape
open ColdStartV13.ForceMixing ColdStartV13.GaussianConvolution
namespace ColdStartV13.VisitGaussianGeometryPackage
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "X" => GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)

/-- A verified mixed package should return the actual Angular paths on the
literal Fit disk. No high-order moment is used or postulated here. -/
theorem actual {U:E→ℝ} {κ a r t ψ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x):
    let S:=VisitGaussianLiteralAngularMoment.originalDisk ι t ψ
    ∃ Y Q:ℝ×X→Path,
      ContDiffOn ℝ ∞ Y S ∧ ContDiffOn ℝ ∞ Q S ∧
      (∀ p∈S,
        Y p=affine r t (signedAngle ψ p.1) p.2+orderedOp r t (signedAngle ψ p.1) (Q p) ∧
        ∀ u,Q p u=posteriorForce (scaledPotential U a)
          (width r t (signedAngle ψ p.1) u) (Y p u)):=by
  intro S
  obtain ⟨Y,Q,hY,hQ,hE,_⟩:=
    SignedAngularActualDomain.original_domain (t:=t) (ψ:=ψ) hk ha hr hr1 hsmall hU hsc hLip x₀ hmode
  exact ⟨Y,Q,hY,hQ,hE⟩
end
end ColdStartV13.VisitGaussianGeometryPackage

#check ColdStartV13.VisitGaussianTerminalPackedMoment.coordinate
#print axioms ColdStartV13.VisitGaussianGeometryPackage.actual
