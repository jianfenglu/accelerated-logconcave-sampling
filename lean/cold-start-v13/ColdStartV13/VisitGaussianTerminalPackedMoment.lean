import ColdStartV13.VisitGaussianLiteralAngularMoment
import ColdStartV13.VisitGaussianFitGaussianPull
import ColdStartV13.VisitGaussianFitNumericSupport
import ColdStartV13.VisitGaussianReadCoordinatesCut

open Set MeasureTheory ProbabilityTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.ImplicitRowVolterra ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularChart
open ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.VisitGaussianCanonicalAngularPull ColdStartV13.VisitGaussianLiteralAngularMoment
open ColdStartV13.VisitGaussianLocalNumeric

namespace ColdStartV13.VisitGaussianTerminalPackedMoment
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "X"=>GainInput (J:=Bool) (ι:=ι)
local notation "I"=>Set.Icc (0:ℝ) 1
local notation "QPath"=>C(Set.Icc (0:ℝ) 1,E)

/-- Take an actual signed terminal force at order n=k+1 through
the literal physical packed seeds, retaining the same Gaussian law.
The center is an input coordinate (original geometric center/r), not
an extra sampled coordinate and not a law replacement. -/
theorem coordinate (moment:OriginalMoment ι)
    {U:E→ℝ} {κ a r t ψ z:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (m:E) (hmode:∀x,U m≤U x)
    (hz:t^2+(signedAngle ψ z)^2<1) (hψ:|ψ|≤1) (hT:|ψ|≤4*(1-t^2-(signedAngle ψ z)^2))
    (Y Q:ℝ×X→QPath) (hQ:ContDiffOn ℝ ∞ Q (originalDisk ι t ψ))
    (hPhys:∀p∈originalDisk ι t ψ,
      Y p=affine r t (signedAngle ψ p.1) p.2+orderedOp r t (signedAngle ψ p.1) (Q p) ∧
      ∀u,Q p u=posteriorForce (scaledPotential U a) (width r t (signedAngle ψ p.1) u) (Y p u))
    (x:E) (L n:ℕ) (hn:0<n) (hnL:n≤L) (i:ι):
    let D:=fun v:E×E=>iteratedDeriv n (fun s=>Q (s,packed x v.1 v.2) ⟨1,by norm_num⟩) z i
    MemLp D 2 ((stdGaussian E).prod (stdGaussian E)) ∧
    (∫v,(D v)^2 ∂((stdGaussian E).prod (stdGaussian E)))≤(Fintype.card ι:ℝ)*(G L)^(66*L):=by
  intro D
  let j:=n-1
  have e:j+1=n:=by dsimp [j];omega
  have H:=moment hk ha hr hr1 hsmall hU hsc hLip m hmode hz hψ hT Y Q hQ hPhys x L j (by dsimp [j];omega)
  rw [e] at H
  have HB:(Real.sqrt (Fintype.card ι:ℝ)*originalBound L^(33*L))^2=(Fintype.card ι:ℝ)*(G L)^(66*L):=by
    change (Real.sqrt (Fintype.card ι:ℝ)*G L^(33*L))^2=(Fintype.card ι:ℝ)*G L^(66*L)
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul,show 33*L*2=66*L by omega]
  exact attach Q x i z n ((Fintype.card ι:ℝ)*(G L)^(66*L)) ⟨H.1,H.2.trans_eq HB⟩
end
end ColdStartV13.VisitGaussianTerminalPackedMoment

#print axioms ColdStartV13.VisitGaussianTerminalPackedMoment.coordinate

