import ColdStartV13.VisitFreshSkewOrbit
import ColdStartV13.GainForwardClock
import ColdStartV13.GaussianSobolev
import ColdStartV13.GainActualForwardClock
import Mathlib.Analysis.ODE.ExistUnique
namespace ColdStartV13.VisitCoefficientLightOrbitUnique
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainSkewScalar ColdStartV13.GainForwardClock ColdStartV13.GainActualForwardClock ColdStartV13.GaussianConvolution
open scoped NNReal ContDiff
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "Z"=>E×E
theorem flow_unique (v:Z→Z) (hv:ContDiff ℝ 1 v) (f g:ℝ→Z) (h0:f 0=g 0)
    (hf:∀t∈Icc (0:ℝ) 1,HasDerivAt f (v (f t)) t)
    (hg:∀t∈Icc (0:ℝ) 1,HasDerivAt g (v (g t)) t) :
    Set.EqOn f g (Icc (0:ℝ) 1) := by
  have cf:ContinuousOn f (Icc (0:ℝ) 1):=fun t ht=>(hf t ht).continuousAt.continuousWithinAt
  have cg:ContinuousOn g (Icc (0:ℝ) 1):=fun t ht=>(hg t ht).continuousAt.continuousWithinAt
  have cs:IsCompact (f '' (Icc (0:ℝ) 1) ∪ g '' (Icc (0:ℝ) 1)):=(isCompact_Icc.image_of_continuousOn cf).union (isCompact_Icc.image_of_continuousOn cg)
  obtain ⟨R,hR⟩:=(Metric.isBounded_iff_subset_closedBall (0:Z)).1 cs.isBounded
  let K:=Metric.closedBall (0:Z) R
  obtain ⟨L,hL⟩:=hv.contDiffOn.exists_lipschitzOnWith (by decide) (convex_closedBall (0:Z) R) (isCompact_closedBall (0:Z) R)
  apply ODE_solution_unique_of_mem_Icc_right (v:=fun _=>v) (s:=fun _=>K) (K:=L) (fun _ _=>hL) cf
    (fun t ht=>(hf t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) _ cg (fun t ht=>(hg t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) _ h0
  · intro t ht;exact hR (Or.inl ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩)
  · intro t ht;exact hR (Or.inr ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩)


def ode (U:E→ℝ) (a r s:ℝ) (S:Z→ℝ→E):Prop:=
  let F:=scaledPotential U a
  ∀y,S y 0=y.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (S y)
    (-r • axisForce (gibbs F) F r y.1 t (S y t)) (Icc 0 s) t
def vector (U:E→ℝ) (a r s:ℝ) (x:E) (δ:ℝ) (S:Z→ℝ→E) (φ:E≃E) (z:Z):Z:=
  let F:=scaledPotential U a
  let M:=-((fderiv ℝ φ.symm (φ z.1)).comp (fderiv ℝ (fun y=>S (y,z.1) s) x))
  δ • (M z.2,meanForce (gibbs F) F r x-axisForce (gibbs F) F r x s (φ z.1))

theorem charts {U:E→ℝ} {κ a r s:ℝ} (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hs:0<s) (hs1:s<1) (x:E) (δ:ℝ)
    (S T:Z→ℝ→E) (φ ψ:E≃E)
    (hS:ode U a r s S) (he:∀w,φ w=S (x,w) s) (hT:ode U a r s T) (he':∀w,ψ w=T (x,w) s):
    φ=ψ ∧ vector U a r s x δ S φ=vector U a r s x δ T ψ := by
  let F:=scaledPotential U a
  let f:=meanForce (gibbs F) F
  let L:ℝ≥0:=⟨a,ha.le⟩
  have hl(q:ℝ)(hq:0<q)(hqr:q≤r):LipschitzWith L (f q):=actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  have h(y:Z):S y s=T y s:=axis_paths_agree S T f hr hs hs1 L hl hS hT y s (right_mem_Icc.2 hs.le)
  have e:φ=ψ:=Equiv.ext (fun w=>(he w).trans ((h (x,w)).trans (he' w).symm))
  refine ⟨e,?_⟩
  subst ψ
  funext z
  have e':(fun y=>S (y,z.1) s)=(fun y=>T (y,z.1) s):=funext (fun y=>h (y,z.1))
  simp only [vector,e']

theorem physical_unique {U:E→ℝ} {κ a r s:ℝ} (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hs:0<s) (hs1:s<1) (x:E) (δ:ℝ)
    (S T:Z→ℝ→E) (φ ψ:E≃E) (Ψ Φ:ℝ→Z→Z)
    (hS:ode U a r s S) (he:∀w,φ w=S (x,w) s) (hT:ode U a r s T) (he':∀w,ψ w=T (x,w) s)
    (h0:∀z,Ψ 0 z=z) (h0':∀z,Φ 0 z=z)
    (hΨ:∀t∈Icc (0:ℝ) 1,∀z,HasDerivAt (fun v=>Ψ v z) (vector U a r s x δ S φ (Ψ t z)) t)
    (hΦ:∀t∈Icc (0:ℝ) 1,∀z,HasDerivAt (fun v=>Φ v z) (vector U a r s x δ T ψ (Φ t z)) t):
    φ=ψ ∧ ∀t∈Icc (0:ℝ) 1,Ψ t=Φ t := by
  obtain ⟨B,ζ,hζ,hB,_,hreg,_⟩:=VisitFreshSkewOrbit.physical_orbit hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x δ
  have eqB:=charts hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x δ S B φ ζ hS he hB hζ
  have eq':=charts hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x δ S T φ ψ hS he hT he'
  have smooth:ContDiff ℝ 1 (vector U a r s x δ S φ):=by rw [eqB.2];exact hreg
  rw [←eq'.2] at hΦ
  refine ⟨eq'.1,?_⟩;intro t ht
  funext z
  exact flow_unique _ smooth _ _ ((h0 z).trans (h0' z).symm) (fun t ht=>hΨ t ht z) (fun t ht=>hΦ t ht z) ht
end
end ColdStartV13.VisitCoefficientLightOrbitUnique
#print axioms ColdStartV13.VisitCoefficientLightOrbitUnique.physical_unique

