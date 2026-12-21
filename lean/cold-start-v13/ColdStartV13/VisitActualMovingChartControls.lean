import ColdStartV13.VisitMovingChartControls
import ColdStartV13.VisitActualTimeMaterialScore
namespace ColdStartV13.VisitActualMovingChartControls
open ColdStartV13.VisitMovingChartControls ColdStartV13.VisitInitialArrayUniformInverse ColdStartV13.VisitInitialArrayMarkPrices
open ColdStartV13.VisitFreshThirdCalculus
open scoped NNReal ContDiff
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GainActualForwardClock ColdStartV13.ForceMixing ColdStartV13.Precision
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitTimeChartContinuity
open ColdStartV13.VisitChartDivergence ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open ColdStartV13.GibbsCurvature ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitController ColdStartV13.VisitActualMixedArrayDensity
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitSpareRead
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitGrid ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitMovingRelativeNativeScore ColdStartV13.VisitCovectorPairTransport
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.FisherHeatPointwise
noncomputable section
set_option maxHeartbeats 1300000

abbrev IntTime := Ioo (0:ℝ) (1/2)
theorem closed_mem (t : IntTime) : t.val∈Icc (0:ℝ) (1/2) := ⟨t.property.1.le,t.property.2.le⟩
theorem compact_origin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ×E→E) (hT : ContDiff ℝ 3 T) :
    ∃ K : NNReal, ∀ t : IntTime, ‖T (t.val,0)‖≤K ∧ ‖vel T t.val 0‖≤K := by
  have h₁ : Continuous (fun t : ℝ=>T (t,0)) := hT.continuous.comp (continuous_id.prodMk continuous_const)
  have h₂ : Continuous (fun t : ℝ=>vel T t 0) := ((hT.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
    (continuous_id.prodMk continuous_const)
  obtain ⟨a,ha⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1/2)).bddAbove_image h₁.norm.continuousOn
  obtain ⟨b,hb⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1/2)).bddAbove_image h₂.norm.continuousOn
  refine ⟨(max a b).toNNReal,fun t=>⟨?_,?_⟩⟩
  · exact ((ha (mem_image_of_mem _ (closed_mem t))).trans (le_max_left a b)).trans (Real.le_coe_toNNReal _)
  · exact ((hb (mem_image_of_mem _ (closed_mem t))).trans (le_max_right a b)).trans (Real.le_coe_toNNReal _)
theorem actual {d n A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U) (hU : ContDiff ℝ 1 U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : Space d) (hmode : ∀ x,U x₀≤U x)
    (R : Space d→L[ℝ]ArraySpace n d) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ (Space d)) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hgrid := (scheduled_row_inputs hA hK hdy hCut).1
    let T := chartT F hgrid R
    ∀ e : IntTime→State d n≃State d n, (∀t z,e t z=T (t.val,z)) →
      Controls e (fun t=>vel T t.val) := by
  intro F hgrid T e he
  have hD (r : ℝ) (hr : 0<r) : ContDiff ℝ 3 (F.force r) := by
    let V := scaledPotential U (Precision.a A K)
    let ff := meanForce (gibbs V) V
    have hC : ContDiffOn ℝ 3 (Function.uncurry ff) (Ioi (0:ℝ) ×ˢ (univ : Set (Space d))) :=
      actual_meanForce_joint_smooth hk (a_pos (A:=A) (K:=K) (by omega : 1 ≤ K)) hU hSC hLip x₀ hmode 3
    have he : F.force = ff := by
      unfold F posteriorFrame scheduledFrame
      generalize scheduled_row_inputs hA hK hdy hCut = c
      rcases c with ⟨_,_,_,_,_,_,_⟩
      rfl
    rw [he,← contDiffOn_univ]
    let g : Space d → ℝ × Space d := fun y => (r,y)
    have hg : ContDiff ℝ 3 g := contDiff_const.prodMk contDiff_id
    have hmaps : MapsTo g univ (Ioi (0:ℝ) ×ˢ (univ : Set (Space d))) := fun _ _ => ⟨hr,mem_univ _⟩
    change ContDiffOn ℝ 3 ((Function.uncurry ff) ∘ g) univ
    exact hC.comp hg.contDiffOn hmaps
  have hforce := fun i : Clock (s*A) => hD _ (rootRadius_bounds (s*A) i).1
  have hT : ContDiff ℝ 3 T := chart_smooth F hgrid hforce R

  have hs (t : IntTime) : ContDiff ℝ 3 (e t) := by
    rw [show ⇑(e t)=(fun z=>T (t.val,z)) from funext (he t)]
    exact hT.comp (contDiff_const.prodMk contDiff_id)
  have hi (t : IntTime) : ContDiff ℝ 3 (e t).symm := by
    have ht : 2*t.val∈Icc (0:ℝ) 1 := ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
    obtain ⟨D,hD,_,_,hi⟩ := actual_initial_momentum_diffeomorphism_three (depth:=0)
      hA hK hdy hCut hk hSC hU hLip x₀ hmode (2*t.val) ht
    have hEq : e t=rowEquiv R hR D := by
      apply Equiv.ext; intro z
      rw [he]
      change _=(z.1,z.2+R (D z.1 (R.adjoint z.2)-R.adjoint z.2))
      rw [hD]; rfl
    rw [hEq]; exact replaceRow_smooth_three R (fun x=>⇑(D x).symm) hi
  obtain ⟨L,hL⟩ := actual_uniform hA hK hdy hCut hk hSC hU hLip x₀ hmode R hR
  have hlip (t : IntTime) : LipschitzWith L (e t) ∧ LipschitzWith L (e t).symm := by
    obtain ⟨q,hq,hf,hi⟩ := hL t.val (closed_mem t)
    have heq : e t=q := Equiv.ext (fun z=>(he t z).trans (hq z).symm)
    exact heq ▸ ⟨hf,hi⟩
  let g := fun (t : IntTime) (b : Bool)=>mark F hgrid R t.val b
  let p := fun j : ℕ=>‖inj R‖*((j.factorial:ℝ)*(14680064*(Precision.q A K)⁻¹^5*Precision.a A K)*2^j*‖proj R‖^j)
  have hp (t : IntTime) (b : Bool) (j : ℕ) (hj : 0<j) (hj3 : j≤3) (x) :
      ContDiff ℝ ω (g t b) ∧ ‖iteratedFDeriv ℝ j (g t b) x‖≤p j :=
    uniform hA hK hdy hCut hk hU hSC hLip x₀ hmode R t.val (closed_mem t) b j hj hj3 x
  have hV (t : IntTime) : vel T t.val=g t true := funext (chart_speed F hgrid R hforce t.val)
  let idc := ContinuousLinearMap.id ℝ (State d n)
  have heq (t : IntTime) : ⇑(e t)=(⇑idc+g t false) := funext (fun z=>(he t z).trans (chart_displacement F hgrid R t.val z))
  have ha : ∀x,iteratedFDeriv ℝ 2 (⇑idc) x=0 := by
    intro x; apply norm_eq_zero.mp
    rw [←second_norm,show fderiv ℝ (⇑idc)=(fun _=>idc) from funext (fun _=>idc.hasFDerivAt.fderiv),(hasFDerivAt_const idc x).fderiv,norm_zero]
  obtain ⟨O,hO⟩ := compact_origin T hT
  refine ⟨hs,hi,⟨L,hlip⟩,uniformOfReal (p 2) ?_,⟨(p 3).toNNReal,?_⟩,?_,uniformOfReal (p 1) ?_,uniformOfReal (p 2) ?_,⟨O,fun t=>by rw [he]; exact hO t⟩⟩
  · intro t x
    obtain ⟨hg,hp'⟩ := hp t false 2 (by norm_num) (by norm_num) x
    change ‖fderiv ℝ (fderiv ℝ (e t)) x‖≤_
    rw [second_norm,heq,iteratedFDeriv_add_apply idc.contDiff.contDiffAt (hg.of_le (show (2:WithTop ℕ∞)≤ω by simp)).contDiffAt,ha,zero_add]
    exact hp'
  · intro t x
    obtain ⟨hg,hp'⟩ := hp t false 3 (by norm_num) (by norm_num) x
    rw [heq,iteratedFDeriv_add_apply idc.contDiff.contDiffAt (hg.of_le (show (3:WithTop ℕ∞)≤ω by simp)).contDiffAt,
      third_linear_zero,zero_add]
    exact hp'.trans (Real.le_coe_toNNReal _)
  · intro t; rw [hV]; exact (hp t true 2 (by norm_num) (by norm_num) 0).1.of_le (by simp)
  · intro t x; change ‖fderiv ℝ (vel T t.val) x‖≤_
    rw [hV]; simpa only [norm_iteratedFDeriv_one] using (hp t true 1 (by norm_num) (by norm_num) x).2
  · intro t x; change ‖fderiv ℝ (fderiv ℝ (vel T t.val)) x‖≤_
    rw [hV,second_norm]; exact (hp t true 2 (by norm_num) (by norm_num) x).2
end
end ColdStartV13.VisitActualMovingChartControls
#print axioms ColdStartV13.VisitActualMovingChartControls.actual
