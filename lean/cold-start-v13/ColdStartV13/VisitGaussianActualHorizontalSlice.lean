import ColdStartV13.V13SignedAngularGeometryCoreBundle
import ColdStartV13.VisitGaussianLiteralAngularMoment
import ColdStartV13.VisitGaussianActualOriginalMoment
import ColdStartV13.VisitGaussianFitGaussianPull
import ColdStartV13.VisitGaussianTerminalPackedMoment
import ColdStartV13.VisitGaussianFitCubeSupport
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
open ColdStartV13.VisitGaussianHorizontalGraded ColdStartV13.VisitGaussianHorizontalSignedDonor
open ColdStartV13.VisitGaussianLiteralAngularMoment ColdStartV13.VisitLocalHorizontalJets
open ColdStartV13.VisitGaussianLocalNumeric ColdStartV13.VisitShift
open ColdStartV13.VisitGaussianGradedMaterialJet
namespace ColdStartV13.VisitGaussianActualHorizontalSlice
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "X"=>GainInput (J:=Bool) (ι:=ι)
local notation "Path"=>C(UnitInterval,E)
local notation "Γ"=>(Measure.prod (stdGaussian E) (stdGaussian E))

omit [DecidableEq ι] in
theorem order (moment:OriginalMoment ι) {U:E→ℝ} {κ a r R θ b:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsm:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:E) (hmode:∀x,U x₀≤U x)
    (p L n:ℕ) (hn:0<n) (hnL:n≤L) (hnm:n≤2^p) (v:ℝ) (hv:v∈unit) (i:ι)
    (hα:((2^p:ℕ):ℝ)*alpha p R≤L) (ha':alpha p R≤1/2)
    (hb:0<b) (hb1:b≤1) (hbθ:θ^2≤(1-b^2)/2) (hbd:b^2+θ^2<1)
    (hT:∀v∈unit,time p R v∈Icc (0:ℝ) b)
    (A:ℝ→ℝ→E→E→E) (hA0:∀θ y w,A 0 θ y w=w)
    (hA:∀t∈Icc (0:ℝ) b,∀y w,HasDerivAt (fun k=>A k θ y w)
      ((-r) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2-θ^2)) (y+(r*t) • A t θ y w)) t)
    (x:E) (hc:Measurable (fun g=>GainAngleRead.shiftedCenter A r x g θ))
    (Ψ:E×E→E×E) (hΨ:MeasurePreserving Ψ Γ Γ):
    let f:=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
    let F:=fun s z=>orderedForce A f r x (Ψ z).1 (Ψ z).2 (time p R s) θ i
    let D:=fun z=>iteratedDerivWithin n (fun s=>F s z) unit v
    let B:ℝ:=(Fintype.card ι:ℝ)*(G L)^(66*L)
    MemLp D 2 Γ ∧ (∫z,(D z)^2 ∂Γ)≤((n.factorial:ℝ)*(8*(L:ℝ))^n)^2*((n:ℝ)*B):=by
  intro f F D B
  let h:=Real.sqrt (1-θ^2)
  let t:=time p R v
  let ψ:=(1-(t/h)^2)/2
  let ζ:=fun w=>1/2-time p R w/(ψ*h)
  let J:=Icc ((1/2:ℝ)-b/(h*ψ)) (1/2)
  have hh₀:0<1-θ^2:=by nlinarith only [hbd,sq_nonneg b]
  have hh:0<h:=Real.sqrt_pos.2 hh₀
  have hh1:h≤1:=Real.sqrt_le_one.2 (by linarith only [sq_nonneg θ])
  have hbh:b<h:=Real.lt_sqrt_of_sq_lt (by linarith only [hbd])
  have ht:t∈Icc (0:ℝ) b:=hT v hv
  have htn:0≤t/h:=div_nonneg ht.1 hh.le
  have htu:t/h<1:=(div_lt_one hh).2 (ht.2.trans_lt hbh)
  have hψ:0<ψ:=by dsimp only [ψ];nlinarith only [mul_nonneg htn (sub_nonneg.mpr htu.le),htu]
  have hψ1:|ψ|≤1:=by rw [abs_of_nonneg hψ.le];dsimp [ψ];nlinarith only [sq_nonneg (t/h)]
  have hζ:ζ v∈J:=by
    have hden:0<h*ψ:=mul_pos hh hψ
    change 1/2-b/(h*ψ)≤1/2-t/(ψ*h) ∧ 1/2-t/(ψ*h)≤1/2
    rw [mul_comm ψ h]
    exact ⟨by linarith only [div_le_div_of_nonneg_right ht.2 hden.le],by linarith only [div_nonneg ht.1 hden.le]⟩
  have hhΨ(s)(hs:s∈J):0≤signedAngle ψ s ∧ signedAngle ψ s≤b/h:=by
    constructor
    · unfold signedAngle;exact mul_nonneg hψ.le (sub_nonneg.mpr hs.2)
    · apply (le_div_iff₀ hh).2
      have H:1/2-s≤b/(h*ψ):=by linarith only [hs.1]
      have H':(1/2-s)*(h*ψ)≤b:=(le_div_iff₀ (mul_pos hh hψ)).1 H
      unfold signedAngle
      exact (show ψ*(1/2-s)*h=(1/2-s)*(h*ψ) by ring).le.trans H'
  have hd(s)(hs:s∈J):(0:ℝ)^2+(signedAngle ψ s)^2<1:=by
    obtain ⟨h₀,h₁⟩:=hhΨ s hs
    have hupper:=h₁.trans_lt ((div_lt_one hh).2 hbh)
    nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr hupper.le),hupper]
  have hEqζ:signedAngle ψ (ζ v)=t/h:=by dsimp [ζ,t,signedAngle];field_simp; ring
  have hTan:|ψ|≤4*(1-(0:ℝ)^2-(signedAngle ψ (ζ v))^2):=by
    rw [abs_of_nonneg hψ.le,hEqζ]
    dsimp [ψ]
    have hD:(t/h)^2<1:=by nlinarith only [mul_nonneg htn (sub_nonneg.mpr htu.le),htu]
    nlinarith only [hD]
  have hρ:0<r*h:=mul_pos hr hh
  have hρ1:r*h≤1:=(mul_le_of_le_one_right hr.le hh1).trans hr1
  obtain ⟨Y,Q,_,hQ,hPhys,_⟩:=original_domain (t:=(0:ℝ)) (ψ:=ψ) hk ha hρ hρ1 hsm hU hsc hLip x₀ hmode
  have hreg(s)(hs:s∈J)(w:X):ContDiffAt ℝ n Q (s,w):=
    (hQ.contDiffAt ((region_open _ _).mem_nhds (hd s hs))).of_le (by simp)
  have hE(s)(hs:(signedAngle ψ s)^2<1)(w:X):
      Y (s,w)=affine (r*h) 0 (signedAngle ψ s) w+orderedOp (r*h) 0 (signedAngle ψ s) (Q (s,w)) ∧
      ∀u,Q (s,w) u=posteriorForce (scaledPotential U a) (width (r*h) 0 (signedAngle ψ s) u) (Y (s,w) u):=
    hPhys (s,w) (by change (0:ℝ)^2+(signedAngle ψ s)^2<1; simpa only [zero_pow (by decide:2≠0),zero_add] using hs)
  have hCost(j:Fin n)(y:E):
      let K:=fun z:E×E=>iteratedDeriv (j.val+1) (fun u=>Q (u,packed y z.1 z.2) ⟨1,by norm_num⟩) (ζ v) i
      MemLp K 2 Γ ∧ (∫z,(K z)^2 ∂Γ)≤B:=by
    exact VisitGaussianTerminalPackedMoment.coordinate moment hk ha hρ hρ1 hsm hU hsc hLip x₀ hmode
      (hd (ζ v) hζ) hψ1 hTan Y Q hQ hPhys y L (j.val+1) (by omega) (by have:=j.isLt;omega) i
  let S:=fun (y:E×E) (t:ℝ)=>A t θ y.1 y.2
  have hS(y:E×E):S y 0=y.2 ∧ ∀t∈Icc (0:ℝ) b,HasDerivWithinAt (S y)
      ((-r) • horizontal f y.1 r θ (t,S y t)) (Icc (0:ℝ) b) t:=
    ⟨hA0 _ _ _,fun t ht=>(hA t ht y.1 y.2).hasDerivWithinAt⟩
  exact lift hk ha hr hr1 hU hsc hLip x₀ hmode p n hn hnm v hv i hα ha' hb hb1 hbθ hbd
    hT S hS (fun g=>GainAngleRead.shiftedCenter A r x g θ) hc Ψ hΨ Y Q hreg hE B hCost
theorem actual {U:E→ℝ} {κ a r R θ b:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsm:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:E) (hmode:∀x,U x₀≤U x)
    (p L n:ℕ) (hn:0<n) (hnL:n≤L) (hnm:n≤2^p) (v:ℝ) (hv:v∈unit) (i:ι)
    (hα:((2^p:ℕ):ℝ)*alpha p R≤L) (ha':alpha p R≤1/2)
    (hb:0<b) (hb1:b≤1) (hbθ:θ^2≤(1-b^2)/2) (hbd:b^2+θ^2<1)
    (hT:∀v∈unit,time p R v∈Icc (0:ℝ) b)
    (A:ℝ→ℝ→E→E→E) (hA0:∀θ y w,A 0 θ y w=w)
    (hA:∀t∈Icc (0:ℝ) b,∀y w,HasDerivAt (fun k=>A k θ y w)
      ((-r) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2-θ^2)) (y+(r*t) • A t θ y w)) t)
    (x:E) (hc:Measurable (fun g=>GainAngleRead.shiftedCenter A r x g θ))
    (Ψ:E×E→E×E) (hΨ:MeasurePreserving Ψ Γ Γ):
    let f:=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
    let F:=fun s z=>orderedForce A f r x (Ψ z).1 (Ψ z).2 (time p R s) θ i
    let D:=fun z=>iteratedDerivWithin n (fun s=>F s z) unit v
    let B:ℝ:=(Fintype.card ι:ℝ)*(G L)^(66*L)
    MemLp D 2 Γ ∧ (∫z,(D z)^2 ∂Γ)≤((n.factorial:ℝ)*(8*(L:ℝ))^n)^2*((n:ℝ)*B) := by
  exact order (VisitGaussianActualOriginalMoment.actual ι) hk ha hr hr1 hsm hU hsc hLip x₀ hmode
    p L n hn hnL hnm v hv i hα ha' hb hb1 hbθ hbd hT A hA0 hA x hc Ψ hΨ

end
end ColdStartV13.VisitGaussianActualHorizontalSlice
#print axioms ColdStartV13.VisitGaussianActualHorizontalSlice.actual
#print axioms ColdStartV13.VisitGaussianActualHorizontalSlice.order
