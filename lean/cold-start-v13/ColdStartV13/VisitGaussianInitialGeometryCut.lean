import ColdStartV13.VisitGaussianGeometryPackage

open Set
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.SignedAngularChart ColdStartV13.ImplicitRowVolterra
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalRows
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.SignedAngularSource
open ColdStartV13.QuadratureTensor
namespace ColdStartV13.VisitGaussianInitialGeometryCut
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "X" => GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)

theorem sign_flip (v:ℝ):signedAngle (1/2) (1/2-v)=v/2:=by
  unfold signedAngle
  ring

theorem initial_window {v:ℝ} (hv:v∈unit):
    (0:ℝ)^2+(signedAngle (1/2) (1/2-v))^2<1 ∧
    |(1/2:ℝ)|≤4*(1-(0:ℝ)^2-(signedAngle (1/2) (1/2-v))^2):=by
  rw [sign_flip]
  constructor
  · nlinarith only [mul_nonneg hv.1 (sub_nonneg.mpr hv.2),hv.1,hv.2]
  · norm_num
    nlinarith only [mul_nonneg hv.1 (sub_nonneg.mpr hv.2),hv.1,hv.2]

/-- One genuine two-port initial family, selected once for every order.
The endpoint evaluations stay smooth on the same physical noise tape,
and the restricted centrings are the exact original initial observations. -/
theorem actual {U:E→ℝ} {κ a:ℝ}
    (hk:1≤κ) (ha:0<a) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x):
    let S:=VisitGaussianLiteralAngularMoment.originalDisk ι 0 (1/2)
    ∃ Y Q:ℝ×X→Path,
      ContDiffOn ℝ ∞ Q S ∧
      (∀ p∈S,
        Y p=affine 1 0 (signedAngle (1/2) p.1) p.2+orderedOp 1 0 (signedAngle (1/2) p.1) (Q p) ∧
        ∀ u,Q p u=posteriorForce (scaledPotential U a)
          (width 1 0 (signedAngle (1/2) p.1) u) (Y p u)) ∧
      (∀ v∈unit,∀w:X,
        Y (1/2-v,w)=affine 1 0 (v/2) w+orderedOp 1 0 (v/2) (Q (1/2-v,w)) ∧
        ∀u,Q (1/2-v,w) u=posteriorForce (scaledPotential U a) (width 1 0 (v/2) u) (Y (1/2-v,w) u)) ∧
      ∀ (n:ℕ) (v:ℝ),v∈unit→∀ (w:X) (u:UnitInterval),
        ContDiffAt ℝ n (fun s:ℝ=>Q (s,w) u) (1/2-v):=by
  intro S
  obtain ⟨Y,Q,_,hQ,hE⟩:=VisitGaussianGeometryPackage.actual (t:=(0:ℝ)) (ψ:=(1/2:ℝ))
    hk ha (by norm_num) le_rfl hsmall hU hsc hLip x₀ hmode
  refine ⟨Y,Q,hQ,hE,?_,?_⟩
  · intro v hv w
    simpa only [sign_flip] using hE (1/2-v,w) (initial_window hv).1
  · intro n v hv w u
    have hO:IsOpen S:=SignedAngularActualDomain.region_open 0 (1/2)
    have hin:(1/2-v,w)∈S:=(initial_window hv).1
    have hN:ContDiffAt ℝ n Q (1/2-v,w):=(hQ.contDiffAt (hO.mem_nhds hin)).of_le (by simp)
    have hT:ContDiffAt ℝ n (fun s:ℝ=>(s,w)) (1/2-v):=contDiffAt_id.prodMk contDiffAt_const
    let ev:Path→L[ℝ]E:=ContinuousMap.evalCLM ℝ u
    exact ev.contDiff.contDiffAt.comp (1/2-v) (hN.comp (1/2-v) hT)
end
end ColdStartV13.VisitGaussianInitialGeometryCut

#print axioms ColdStartV13.VisitGaussianInitialGeometryCut.initial_window
#print axioms ColdStartV13.VisitGaussianInitialGeometryCut.actual
