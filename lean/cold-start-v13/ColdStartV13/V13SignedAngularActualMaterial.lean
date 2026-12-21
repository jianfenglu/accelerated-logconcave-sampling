import ColdStartV13.V13SignedAngularMaterialLaw
import ColdStartV13.V13SignedAngularPrefixLaw
import ColdStartV13.V13SignedAngularPhysicalAdjoint
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
open ColdStartV13.GainPath ColdStartV13.GainCenterField ColdStartV13.GaussianSobolev
open ColdStartV13.GaussianObservationTwo ColdStartV13.RegSpaceForceIdentity ColdStartV13.GaussianConvolution
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularCenterColumn
open ColdStartV13.SignedAngularCanonicalInverse ColdStartV13.SignedAngularPhysicalAdjoint
open ColdStartV13.SignedAngularPrefixLaw ColdStartV13.SignedAngularMaterialLaw
open ColdStartV13.SignedAngularCovariantAdjoint ColdStartV13.CurvatureBridge
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularChart ColdStartV13.GibbsCurvature
namespace ColdStartV13.SignedAngularActualMaterial
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "W" => E×E
local notation "X" => E×W
local notation "Path" => C(UnitInterval,E)

/-- The material derivative Eq. (variation) holds on every original
ordered prefix, from the same two initial Gaussian seeds. The tangent
can be chosen separately from both leg velocities at the corner. -/
theorem actual_prefix_material {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hd:t^2+θ^2<1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x)
    (Y Q:X→Path) (hQC:ContDiff ℝ 1 Q)
    (hY:∀p,Y p=affine r t θ (packed p.1 p.2.1 p.2.2)+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u))
    (s:UnitInterval) (x:E) (h:Gain)
    (ψ:W→ℝ) (hψ:ContDiff ℝ 1 ψ) (hψs:HasCompactSupport ψ) (v:E) :
    let F:=scaledPotential U a
    let μ:=gibbs F
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let g:Gain:=(orderedGain t θ false s,orderedGain t θ true s)
    let O:=fun z:W=>observe r t θ Q s (x,z)
    let P:=fun p:Gain×W=>pairForce μ F r (r • x) p.1 p.2
    (∫w,ψ w*inner ℝ (fderiv ℝ P (g,O w) (h,physicalDrift r h (P (g,O w)))) v ∂Γ)=
      ∫w,fderiv ℝ ψ w ((fderiv ℝ O w).inverse (-(centerJacobian μ r g h (r • x,O w) v))) ∂Γ := by
  intro F μ Γ g O P
  have hOC:ContDiff ℝ 1 O:=contDiff_iff_contDiffAt.mpr fun z=>
    (observe_smooth (hQC.contDiffAt (x:=(x,z))) s).comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hh:=ordered_noise_inverse hk ha hr hr1 hU hsc hLip x₀ hmode hd x
    (fun w=>Y (x,w)) (fun w=>Q (x,w)) (fun w=>hY _) (fun w=>hQ _) s
  let eqv:=Equiv.ofBijective O hh.1
  have hI:=inverse_regular eqv hOC (fun z=>(hh.2 z).2)
  let Φ:W≃ₜW:=⟨eqv,hOC.continuous,hI.1.continuous⟩
  have hg:g∈disk:=by
    unfold disk
    change (orderedGain t θ false s)^2+(orderedGain t θ true s)^2<1
    obtain ⟨h₁,h₂⟩:=orderedGain_sq_le t θ s
    exact (add_le_add h₁ h₂).trans_lt hd
  have hPush:Measure.map Φ Γ=(pairObservationJoint μ (r • x) r g.1 g.2).fst:=
    actual_prefix_law hk ha hr hr1 hU hsc hLip x₀ hmode hd x
      (fun w=>Y (x,w)) (fun w=>Q (x,w)) (fun w=>hY _) (fun w=>hQ _) s
  have he(w:W):pull Φ (fun y=>-(centerJacobian μ r g h (r • x,y) v)) w=
      (fderiv ℝ O w).inverse (-(centerJacobian μ r g h (r • x,O w) v)) := by
    unfold pull
    change fderiv ℝ eqv.symm (eqv w) _=_
    rw [hI.2]
    rfl
  have h:=material_law hk ha hr hr1 hU hsc hLip x₀ hmode (r • x) g h hg Φ hI.1 hPush ψ hψ hψs v
  have hh(w:W):Φ w=O w:=rfl
  simpa only [F,μ,Γ,P,he,hh] using h
end
end ColdStartV13.SignedAngularActualMaterial
#print axioms ColdStartV13.SignedAngularActualMaterial.actual_prefix_material

