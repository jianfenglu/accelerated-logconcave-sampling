import ColdStartV13.V13SignedAngularGeometryCoreBundle
import ColdStartV13.VisitGaussianLiteralAngularMoment
import ColdStartV13.VisitGaussianActualOriginalMoment
import ColdStartV13.VisitGaussianFitGaussianPull
import ColdStartV13.VisitGaussianTerminalPackedMoment
import ColdStartV13.VisitGaussianFitCubeSupport
import ColdStartV13.VisitGaussianAngleSliceConsumer
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalRows
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularOrderedLift
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.VisitGrid

open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail ColdStartV13.Quadrature
open ColdStartV13.VisitGaussianCanonicalAngularPull ColdStartV13.VisitGaussianMeasurableSlices
open ColdStartV13.SignedAngularMixedPartial ColdStartV13.SignedAngularActualDomain ColdStartV13.SignedAngularChart
open ColdStartV13.GainAngleRead ColdStartV13.GainAngleFlow ColdStartV13.VisitGaussianInteriorTrueForce
open ColdStartV13.VisitGaussianLiteralAngularMoment
open ColdStartV13.VisitGaussianLocalNumeric ColdStartV13.VisitShift
open ColdStartV13.QuadratureError ColdStartV13.VisitCoefficients
namespace ColdStartV13.VisitGaussianActualAngleSlice
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "X"=>GainInput (J:=Bool) (ι:=ι)
local notation "Path"=>C(UnitInterval,E)
local notation "Γ"=>(Measure.prod (stdGaussian E) (stdGaussian E))

omit [DecidableEq ι] in
theorem actual (moment:OriginalMoment ι) {U:E→ℝ} {κ a r R t b:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsm:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:E) (hmode:∀x,U x₀≤U x)
    (hR:0<R) (hR1:R≤1/2) (ht:0≤t) (hts:t≤endpoint R) (htb:t<b)
    (L k m:ℕ) (hL:2≤L) (hMax:k+5≤L) (hm:0<m) (hfreq:2*(k+4)≤m)
    (A:ℝ→ℝ→E→E→E) (hA0:∀θ y w,A 0 θ y w=w)
    (htube:∀c∈unit,|tilt R L c|<b)
    (hAt:∀c∈unit,∀u∈Ioo (-b) b,∀θ',θ'=0 ∨ θ'=tilt R L c→∀y z,HasDerivAt (fun v=>A v θ' y z)
      ((-r) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-u^2-θ'^2)) (y+(r*u) • A u θ' y z)) u)
    (x:E) (Ψ:E×E→E×E) (hΨ:MeasurePreserving Ψ Γ Γ) (i:ι)
    (c:ℝ) (hc:c∈unit):
    let f:=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
    let F:=fun s z=>orderedForce A f r x (Ψ z).1 (Ψ z).2 t (tilt R L s) i
    let B:ℝ:=(Fintype.card ι:ℝ)*(G L)^(66*L)
    let D:=fun z=>F c z-interpolate m (fun s=>F s z) c
    let S:=fun z=>derivWithin (fun s=>F s z) unit c-interpolateSlope m (fun s=>F s z) c
    let C:=(1+valueNorm m)*(2/((m-1:ℕ):ℝ)^(k+1))
    let P:=(2+slopeNorm m)*(2/((m-1:ℕ):ℝ)^(k+1))
    (MemLp D 2 Γ ∧ (∫z,(D z)^2 ∂Γ)≤C^2*(3*B)) ∧
      (MemLp S 2 Γ ∧ (∫z,(S z)^2 ∂Γ)≤P^2*(3*B)):=by
  intro f F B D S C P
  let ψ:ℝ:=R^2/(L:ℝ)
  have hψ:0<ψ:=by dsimp [ψ];positivity
  have hψR:ψ≤R^2:=div_le_self (sq_nonneg _) (by exact_mod_cast (show 1≤L by omega))
  have hψ₁:|ψ|≤1:=by rw [abs_of_nonneg hψ.le];exact hψR.trans (by nlinarith only [hR,hR1])
  have hθ(s:ℝ):signedAngle ψ s=tilt R L s:=rfl
  have hg(s)(hs:s∈unit):Geometry R L t (signedAngle ψ s):=by
    refine ⟨hR,hR1,by exact_mod_cast hL,ht,hts,?_⟩
    have hh:|(1/2:ℝ)-s|≤1:=by rw [abs_le];constructor <;> linarith only [hs.1,hs.2]
    simpa only [signedAngle,abs_mul,abs_of_nonneg hψ.le,ψ,mul_one] using
      mul_le_mul_of_nonneg_left hh hψ.le
  have hd(s)(hs:s∈unit):t^2+(signedAngle ψ s)^2<1:=by
    have H:=(hg s hs).radial_bounds
    have hP:0<radial t (signedAngle ψ s):=lt_of_lt_of_le (by positivity:0<R/2) H.2.2.1
    nlinarith only [H.1,sq_pos_of_pos hP]
  have hTan(s)(hs:s∈unit):|ψ|≤4*(1-t^2-(signedAngle ψ s)^2):=by
    have H:=(hg s hs).radial_bounds
    have hβ:R/Real.sqrt 2≥0:=by positivity
    have hr2:=pow_le_pow_left₀ hβ H.2.1 2
    rw [div_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ)),H.1] at hr2
    rw [abs_of_nonneg hψ.le];nlinarith only [hr2,hψR,sq_nonneg R]
  obtain ⟨Y,Q,_,hQ,hPhys,_⟩:=original_domain (t:=t) (ψ:=ψ) hk ha hr hr1 hsm hU hsc hLip x₀ hmode
  let X₀:=r⁻¹ • x
  let G:=fun s z=>Q (s,packed X₀ (Ψ z).1 (Ψ z).2) ⟨1,by norm_num⟩ i
  let J:=fun n s z=>iteratedDeriv n (fun k=>G k z) s
  obtain ⟨hC,hD,hM,hPrice⟩:=VisitGaussianAngleSliceConsumer.profiles Q hQ hd X₀ Ψ hΨ i
  have H(n)(hn:0<n)(hnL:n≤L)(s)(hs:s∈unit):
      MemLp (J n s) 2 Γ ∧ (∫z,(J n s z)^2 ∂Γ)≤B:=by
    apply hPrice n s hs B
    exact VisitGaussianTerminalPackedMoment.coordinate moment hk ha hr hr1 hsm hU hsc hLip x₀ hmode
      (hd s hs) hψ₁ (hTan s hs) Y Q hQ hPhys X₀ L n hn hnL i
  have eq(s)(hs:s∈unit)(z:E×E):G s z=F s z:=by
    let v:=Ψ z
    let w:=packed X₀ v.1 v.2
    have h:=hPhys (s,w) (hd s hs)
    rw [hθ s] at h
    exact congrArg (fun y:E=>y i) (center hk ha hr hr1 ht htb (htube s hs) hU hsc hLip x₀ hmode
      (by simpa only [hθ] using hd s hs) x v.1 v.2 A hA0 (hAt s hs) _ _ h.1 h.2).2
  have hD₀:D=(fun z=>J 0 c z-interpolate m (fun s=>J 0 s z) c):=by
    funext z
    simp only [D,J,iteratedDeriv_zero,←eq _ hc z,interpolate,gridRead_eq]
    apply congrArg (fun a:ℝ=>G c z-a)
    exact Finset.sum_congr rfl (fun j _=>by rw [eq _ (node_mem_unitInterval m j) z])
  have hD₁:S=(fun z=>J 1 c z-interpolateSlope m (fun s=>J 0 s z) c):=by
    funext z
    have h:derivWithin (fun s=>F s z) unit c=J 1 c z:=by
      have hUq:UniqueDiffWithinAt ℝ unit c:=uniqueDiffOn_Icc (by norm_num:(0:ℝ)<1) c hc
      have hh:derivWithin (fun s=>J 0 s z) unit c=J (0+1) c z:=
        (hD 0 c hc z).hasDerivWithinAt.derivWithin hUq
      exact (derivWithin_congr (fun s hs=>(eq s hs z).symm) (eq c hc z).symm).trans
        (by simpa only [J,iteratedDeriv_zero,zero_add] using hh)
    simp only [S,h,J,iteratedDeriv_zero,interpolateSlope,gridRead_eq]
    congr 1
    exact Finset.sum_congr rfl (fun j _=>by rw [eq _ (node_mem_unitInterval m j) z])
  have h:=prices Γ J k m m hm (by omega) hfreq hC hD hM B B
    (fun s hs=>H (k+4) (by omega) (by omega) s hs)
    (fun s hs=>H (k+5) (by omega) (by omega) s hs) c hc
  rw [hD₀,hD₁]
  exact h.imp (fun h=>⟨h.1,h.2.trans_eq (by ring)⟩) (fun h=>⟨h.1,h.2.trans_eq (by ring)⟩)
theorem physical {U:E→ℝ} {κ a r R t b:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsm:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:E) (hmode:∀x,U x₀≤U x)
    (hR:0<R) (hR1:R≤1/2) (ht:0≤t) (hts:t≤endpoint R) (htb:t<b)
    (L k m:ℕ) (hL:2≤L) (hMax:k+5≤L) (hm:0<m) (hfreq:2*(k+4)≤m)
    (A:ℝ→ℝ→E→E→E) (hA0:∀θ y w,A 0 θ y w=w)
    (htube:∀c∈unit,|tilt R L c|<b)
    (hAt:∀c∈unit,∀u∈Ioo (-b) b,∀θ',θ'=0 ∨ θ'=tilt R L c→∀y z,HasDerivAt (fun v=>A v θ' y z)
      ((-r) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-u^2-θ'^2)) (y+(r*u) • A u θ' y z)) u)
    (x:E) (Ψ:E×E→E×E) (hΨ:MeasurePreserving Ψ Γ Γ) (i:ι)
    (c:ℝ) (hc:c∈unit):
    let f:=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
    let F:=fun s z=>orderedForce A f r x (Ψ z).1 (Ψ z).2 t (tilt R L s) i
    let B:ℝ:=(Fintype.card ι:ℝ)*(G L)^(66*L)
    let D:=fun z=>F c z-interpolate m (fun s=>F s z) c
    let S:=fun z=>derivWithin (fun s=>F s z) unit c-interpolateSlope m (fun s=>F s z) c
    let C:=(1+valueNorm m)*(2/((m-1:ℕ):ℝ)^(k+1))
    let P:=(2+slopeNorm m)*(2/((m-1:ℕ):ℝ)^(k+1))
    (MemLp D 2 Γ ∧ (∫z,(D z)^2 ∂Γ)≤C^2*(3*B)) ∧
      (MemLp S 2 Γ ∧ (∫z,(S z)^2 ∂Γ)≤P^2*(3*B)) := by
  exact actual (VisitGaussianActualOriginalMoment.actual ι) hk ha hr hr1 hsm hU hsc hLip x₀ hmode
    hR hR1 ht hts htb L k m hL hMax hm hfreq A hA0 htube hAt x Ψ hΨ i c hc

end
end ColdStartV13.VisitGaussianActualAngleSlice
#print axioms ColdStartV13.VisitGaussianActualAngleSlice.physical
#print axioms ColdStartV13.VisitGaussianActualAngleSlice.actual
