import ColdStartV13.V13SignedAngularCanonicalInverse
import ColdStartV13.GainFlowJoint
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainFlowJoint
open ColdStartV13.GainWeakTime ColdStartV13.GainFieldLipschitz ColdStartV13.PosteriorHessianContinuity
open private ColdStartV13.GainGlobal.trajectories_gronwall from ColdStartV13.GainGlobal
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
namespace ColdStartV13.SignedAngularPathInverse
noncomputable section
section Algebra
variable {W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
local notation "R" => W→L[ℝ]W
/-- Canonical inverse of a moving variation, including one-sided
derivatives at the ends of each genuine leg. -/
theorem inverse_on_leg (D:ℝ→R) (t:ℝ) (S:Set ℝ) (ht:t∈S)
    (huniq:UniqueDiffWithinAt ℝ S t) (A:R)
    (hD:HasDerivWithinAt D (A*D t) S t) (hInv:∀s∈S,(D s).IsInvertible):
    HasDerivWithinAt (fun s=>(D s).inverse) (-(D t).inverse * A) S t := by
  let J:=fun s=>(D s).inverse
  let I:=fun L:R=>L.inverse
  have hI:DifferentiableAt ℝ I (D t):=((hInv t ht).contDiffAt_map_inverse (n:=1)).differentiableAt one_ne_zero
  have hJ:=hI.hasFDerivAt.comp_hasDerivWithinAt t hD
  let K:=fderiv ℝ I (D t) (A*D t)
  have hJ':HasDerivWithinAt J K S t:=hJ
  have hE:EqOn (D*J) (fun _:ℝ=>(1:R)) S:=fun s hs=>(hInv s hs).self_comp_inverse
  have hh := hD.mul hJ'
  have hc:HasDerivWithinAt (D*J) (0:R) S t:=(hasDerivWithinAt_const t S (1:R)).congr hE (hE ht)
  have he:=(hh.derivWithin huniq).symm.trans (hc.derivWithin huniq)
  have heq:D t*K+A=0:=by
    change A*D t*J t+D t*K=0 at he
    have hj:D t*J t=1:=(hInv t ht).self_comp_inverse
    simpa only [mul_assoc,hj,mul_one,add_comm] using he
  have hj:J t*D t=1:=(hInv t ht).inverse_comp_self
  have h':=congrArg (fun L:R=>J t*L) (eq_neg_of_add_eq_zero_left heq)
  have hK:K= -(J t)*A :=by
    simpa only [←mul_assoc,hj,one_mul,mul_neg,neg_mul] using h'
  rwa [←hK]
end Algebra

section Actual
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local notation "W" => E×E
/-- An original prefix can start a leg in an already transported chart.
The inverse derivative is taken in the initial original Gaussian seed,
not in the restarted leg coordinates. -/
theorem original_leg_inverse_variation {U:E→ℝ} {κ a r:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (x:E)
    (G:ℝ→Gain) (hG:ContDiff ℝ 1 G) {l b:ℝ} (hlt:l<b)
    (hg:∀u∈Set.Icc l b,G u∈disk)
    (O:W→ℝ→W)
    (hO:∀p u,u∈Set.Icc l b→HasDerivWithinAt (O p)
      (actualVelocity (gibbs (scaledPotential U a)) (scaledPotential U a) r x G u (O p u))
      (Set.Icc l b) u)
    (w:W) (hOl:DifferentiableAt ℝ (fun p=>O p l) w)
    (hInv:∀u∈Set.Icc l b,(fderiv ℝ (fun p=>O p u) w).IsInvertible) :
    let F:=scaledPotential U a
    let μ:=gibbs F
    let A:=fun u=>fieldJacobian μ x r (G u) (deriv G u) (O w u)
    let J:=fun u=>(fderiv ℝ (fun p=>O p u) w).inverse
    ∀u∈Set.Icc l b,HasDerivWithinAt J (-J u*A u) (Set.Icc l b) u := by
  intro F μ A J
  obtain ⟨Y,L,hY,_,_,hLd,_,hLY,_⟩:=v13_gain_flow_jointC1 hk ha hr hr1 hU hsc hLip x₀ hmode x G hG hlt hg
  obtain ⟨K,_,hK,_⟩:=SignedAngularOrderedLaw.leg_law hk ha hr hr1 hU hsc hLip x₀ hmode x G hG hlt hg
  have hEq(p:W)(u:ℝ)(hu:u∈Set.Icc l b):Y (O p l) u=O p u:=by
    have h := ColdStartV13.GainGlobal.trajectories_gronwall hK ((hY (O p l)).2) (hO p) u hu
    rw [(hY (O p l)).1,dist_self,zero_mul,dist_le_zero] at h
    exact h
  let D:=fun u=>fderiv ℝ (fun p=>O p u) w
  let C:=fderiv ℝ (fun p=>O p l) w
  have hEqD (u:ℝ)(hu:u∈Set.Icc l b): D u = (L (O w l) u).comp C :=by
    have h := (hLY u hu (O w l)).comp w hOl.hasFDerivAt
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun p=>(hEq p u hu).symm)).fderiv
  intro u hu
  have he : EqOn (fun t=>(L (O w l) t).comp C) D (Set.Icc l b):=fun t ht=>(hEqD t ht).symm
  have hc := (hLd (O w l) u hu).clm_comp (hasDerivWithinAt_const u (Set.Icc l b) C)
  have hDU : HasDerivWithinAt D (A u*D u) (Set.Icc l b) u:=by
    apply (hc.congr (fun t ht=>(he ht).symm) (he hu).symm).congr_deriv
    simp [F,μ,D,A,hEqD u hu,hEq w u hu,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_assoc]
  exact inverse_on_leg D u _ hu (uniqueDiffOn_Icc hlt u hu) (A u) hDU hInv
end Actual
end
end ColdStartV13.SignedAngularPathInverse
#print axioms ColdStartV13.SignedAngularPathInverse.original_leg_inverse_variation

