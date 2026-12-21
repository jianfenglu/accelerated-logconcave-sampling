import ColdStartV13.VisitInitialActualForceRead
import ColdStartV13.VisitInitialScheduledForceSmooth
import ColdStartV13.VisitInitialPositionCotangent
import ColdStartV13.VisitInitialCotangentJets
import ColdStartV13.VisitInitialReferencePDE
import ColdStartV13.VisitTestedScorePrice

namespace ColdStartV13.VisitInitialEntropyActualVelocity
open Set ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitInitialPositionCotangent ColdStartV13.VisitInitialActualForceRead
open ColdStartV13.VisitInitialScheduledForceSmooth ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.VisitTimeChartJacobi
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitController ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.FisherHeatPointwise ColdStartV13.RelativeDeBruijn
noncomputable section

variable {d n : ℕ}
local notation "X" => Space d
local notation "E" => State d n

/-- The whole physical Eulerian relative velocity is the actual vertical
root-row force defect, at the true output of the original native chart.
No transverse/slanted score or independent momentum law is substituted. -/
theorem actual {A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x)
    (R : X→L[ℝ]ArraySpace n d) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (t : ℝ) (ht : 0<1-t^2) (C : E≃E)
    (he : let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
      let hg := (scheduled_row_inputs hA hK hdy hCut).1
      ∀y,C y=chartT F hg R (t,y)) (y : E) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hg := (scheduled_row_inputs hA hK hdy hCut).1
    let P := gibbs (scaledPotential U (Precision.a A K))
    let T := chartT F hg R
    let Z := R.adjoint y.2
    adv T C t (C y)-initVel (logDensity P (1-t^2)) R t (C y)=
      ((0:X),R (Fout F t y.1 Z-fitted F hg t y.1 Z)) := by
  intro F hg P T Z
  let b := center R t (C y)
  let f := logDensity P (1-t^2)
  let v := Fout F t y.1 Z
  let w := fitted F hg t y.1 Z
  have hFR := VisitInitialActualForceRead.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode R hR t ht C he y
  have hGrad : gradient f b=-v := by
    apply (toDual ℝ X).injective
    ext a
    rw [toDual_gradient,map_neg]
    change fderiv ℝ f b a=-inner ℝ v a
    have hh : -fderiv ℝ f b a=inner ℝ v a := hFR a
    linarith
  have hF := actual_force_rows hA hK hdy hCut hk hSC hU hLip x₀ hmode
  have hAdv : adv T C t (C y)=((0:X),-R w) := by
    unfold adv
    rw [Equiv.symm_apply_apply]
    exact chart_velocity F hg hF R t y
  have hRef : initVel f R t (C y)=((0:X),-R v) := by
    change ((0:X),R (gradient f b))=((0:X),-R v)
    rw [hGrad,map_neg]
  rw [hAdv,hRef]
  apply Prod.ext
  · change (0:X)-0=0
    simp
  · change -(R w)- -(R v)=R (v-w)
    rw [map_sub]
    abel

#print axioms actual
end
end ColdStartV13.VisitInitialEntropyActualVelocity


namespace ColdStartV13.VisitInitialEntropyRawMark
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitNativeTranslatedReference
open ColdStartV13.VisitInitialCotangentJets ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitAmbientGainPDE ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitTestedScorePrice ColdStartV13.VisitDensityRatioCalculus
open ColdStartV13.VisitSparePhysical ColdStartV13.HeatSpatialJets ColdStartV13.HeatEquation
open scoped RealInnerProductSpace
noncomputable section

variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "E" => State d n

/-- Initial reference is exactly the old heat(position) times the
unchanged standard Gaussian array. This is its vertical log action. -/
theorem reference_zero (P : Measure X) [IsProbabilityMeasure P] (R : X→L[ℝ]A)
    (y : E) (w : A) :
    fderiv ℝ (Real.log ∘ rdens P R 0) y (0,w)=-inner ℝ y.2 w := by
  let S : E→L[ℝ]A := ContinuousLinearMap.snd ℝ X A
  let G := fun a : A=>Real.log (stdDensity a)
  have hGs : ContDiff ℝ 2 (stdDensity : A→ℝ) := stdDensity_contDiff
  have hG : Differentiable ℝ G := (hGs.log (fun z=>(stdDensity_pos z).ne')).differentiable (by norm_num)
  have he : (Real.log ∘ rdens P R 0) = fun v : E=>
      Real.log (HeatEquation.density P (1-0^2) v.1)+G v.2 := by
    funext v
    have hP := (gaussian_density_contDiff_pos P (show (0:ℝ)<1-0^2 by norm_num)).2 v.1
    change Real.log (rdens P R 0 v)=_
    unfold rdens ref
    simp only [zero_smul,zero_apply,add_zero]
    exact Real.log_mul hP.ne' (stdDensity_pos v.2).ne'
  let H := fun x : X=>Real.log (HeatEquation.density P (1-0^2) x)
  have hH : Differentiable ℝ H :=
    ((gaussian_density_contDiff_pos P (show (0:ℝ)<1-0^2 by norm_num)).1.log
      (fun x=>((gaussian_density_contDiff_pos P (show (0:ℝ)<1-0^2 by norm_num)).2 x).ne')).differentiable (by norm_num)
  have h := (((hH y.1).hasFDerivAt.comp y (ContinuousLinearMap.fst ℝ X A).hasFDerivAt).add
    ((hG y.2).hasFDerivAt.comp y S.hasFDerivAt)).fderiv
  change fderiv ℝ (fun v : E=>H v.1+G v.2) y=
    (fderiv ℝ H y.1).comp (ContinuousLinearMap.fst ℝ X A)+(fderiv ℝ G y.2).comp S at h
  change (Real.log ∘ rdens P R 0)=(fun v : E=>H v.1+G v.2) at he
  rw [he,h]
  change (fderiv ℝ H y.1) 0+(fderiv ℝ G y.2) w=_
  rw [map_zero,zero_add]
  exact log_std_fderiv y.2 w

/-- Exact p_A action on the genuine root coordinate of the original raw
chart: coefficient s times the very normalized old score zβ. -/
theorem actual (P : Measure X) [IsProbabilityMeasure P]
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
    {p : ℝ} (hp : 0<precisionGain p) (b : Fin n→ℝ) (j : Fin n) {s : ℝ} (hs : s≠0)
    (hCoeff : precisionGain p*b j=s) (y : E) (w : X) :
    let R := lift (d:=d) (basis j)
    fderiv ℝ (fun z=>Real.log (raw k b z/rdens P R 0 z)) y (0,R w)=
      s*inner ℝ (rawZ k p b y) w := by
  intro R
  have hb : b j≠0 := by intro h; simp only [h,mul_zero] at hCoeff; exact hs hCoeff.symm
  have h := raw_mark_read k hk hkP hp b j hb y w
  change inner ℝ (rawZ k p b y) w=(precisionGain p*b j)⁻¹*
    (fderiv ℝ (Real.log ∘ raw k b) y (0,R w)+inner ℝ y.2 (R w)) at h
  have hscale : s*inner ℝ (rawZ k p b y) w=
      fderiv ℝ (Real.log ∘ raw k b) y (0,R w)+inner ℝ y.2 (R w) := by
    rw [h,hCoeff,←mul_assoc,mul_inv_cancel₀ hs,one_mul]
  have hf := raw_jets k hk hkP b
  have hq : RatioTwo (rdens P R 0) :=
    reference_ratio P (show 0<1-(0:ℝ)^2 by norm_num) ((0:ℝ) • R.adjoint)
  have he : (fun z=>Real.log (raw k b z/rdens P R 0 z)) =
      (fun z=>Real.log (raw k b z)-Real.log (rdens P R 0 z)) :=
    funext (fun z=>Real.log_div (hf.2 z).ne' (hq.pos z).ne')
  have hD := (((hf.1.log (fun z=>(hf.2 z).ne')).differentiable (by norm_num) y).hasFDerivAt.sub
    ((hq.smooth.log (fun z=>(hq.pos z).ne')).differentiable (by norm_num) y).hasFDerivAt).fderiv
  rw [he]
  change fderiv ℝ ((fun z=>Real.log (raw k b z))-(fun z=>Real.log (rdens P R 0 z))) y (0,R w)=_
  rw [hD]
  change fderiv ℝ (Real.log ∘ raw k b) y (0,R w)-fderiv ℝ (Real.log ∘ rdens P R 0) y (0,R w)=_
  rw [reference_zero,sub_neg_eq_add,←hscale]

#print axioms reference_zero
#print axioms actual
end
end ColdStartV13.VisitInitialEntropyRawMark
