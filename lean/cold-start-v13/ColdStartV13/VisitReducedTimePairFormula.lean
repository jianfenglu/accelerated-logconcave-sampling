import ColdStartV13.VisitCertifiedTimePairColumn
import ColdStartV13.VisitInitialMixedCancellation
import ColdStartV13.VisitFiniteSparePair
import ColdStartV13.VisitActualRawSecond
namespace ColdStartV13.VisitReducedTimePairFormula
open ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitActualRawSecond ColdStartV13.VisitActualTimeMaterialScore
open ColdStartV13.VisitRelativePairAdjoint ColdStartV13.VisitMovingPairMaterial ColdStartV13.VisitEulerianDensityPair
open ColdStartV13.VisitFiniteSparePair
open ColdStartV13.VisitInitialMixedCancellation ColdStartV13.VisitInitialPureCancellation ColdStartV13.VisitInitialSpareInvariance
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitSpareTranslation ColdStartV13.VisitJointPairAdjoint ColdStartV13.VisitNativePairAdjoints
open ColdStartV13.VisitTranslatedReferenceHessian (hess)
open ColdStartV13.VisitActualMixedGainTape (paddedRows_length)
open ColdStartV13.VisitNativeTranslatedReference
open InnerProductSpace
open Filter
open scoped Topology
open ColdStartV13.VisitNativeObservedMoment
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
open ColdStartV13.VisitMovingRelativeNativeScore
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.FisherHeatPointwise
noncomputable section
set_option maxHeartbeats 1300000
theorem pair_column {d A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (jstep : ℕ)
    (H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw → List (Edge (s*A))) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows (s*A) H nw g₁ g₂).length → ℝ)
    (hζ₀ : ∀ i, 0 ≤ ζ i) (hζ₁ : ∀ i, ζ i ≤ 1)
    {p : ℝ} (hp : 10 ≤ p) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hgrid := (scheduled_row_inputs hA hK hdy hCut).1
    let n := (paddedRows (s*A) H nw g₁ g₂).length
    let R := lift (d:=d) (basis (0 : Fin (n+1)))
    let T := chartT F hgrid R
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    let ν := vol d (n+1)
    let IT := Ioo (0:ℝ) (1/2)
    ∃ e : ℝ→(State d (n+1) ≃ State d (n+1)), ∃ f : State d (n+1)→ℝ,
      μ = densityLaw ν f ∧ RatioTwo f ∧ (∀ t∈IT, ∀ z,e t z=T (t,z)) ∧
      (∀ t∈IT, μ.map (fun z=>T (t,z)) = densityLaw ν (obs (e t) f)) ∧
      ∀ (t : ℝ) (_ht : t∈IT),
        let P := gibbs (scaledPotential U (Precision.a A K))
        let L := fun a : ℝ×State d (n+1)=>Real.log (obs (e a.1) f a.2)-Real.log (rdens P R a.1 a.2)
        let B := initVel (logDensity P (1-t^2)) R t
        let W := fun z : State d (n+1)=>let y := (e t).symm z; ((0 : Space d),-R (fitted F hgrid t y.1 (R.adjoint y.2)))
        let _V := fun z=>W z-B z
        let law := fun r=>μ.map (fun z=>T (r,z))
        let α := coeff (paddedCoeff (s*A) H nw g₁ g₂) ζ p
        let Δ := fun x : State d (n+1)=>let y := (e t).symm x;
          -fitted F hgrid t y.1 (R.adjoint y.2)-gradient (logDensity P (1-t^2)) (center R t x)
        let D0 := t • R.adjoint
        let C0 := VisitTranslatedReferenceHessian.center D0
        HasDerivAt (fun r=>∫ y,inner ℝ (VisitFiniteSparePair.U (slice L r) y) (Z (slice L r) α y) ∂law r)
          (∫ y, ∑ i : Fin d,(dir (slice L t) (α • Sdir n i) y *
            (t*hess P (1-t^2) (C0 y) ((Xdir n i).1) (Δ y) +
              dir (slice L t) (I R (Hvec P (1-t^2) (C0 y) ((Xdir n i).1))) y) +
            fderiv ℝ (dir (slice L t) (I R (fderiv ℝ Δ y (Xdir n i)))) y (α • Sdir n i)) ∂law t) t := by
  intro F hgrid n R T μ ν IT
  obtain ⟨e,f,hμ,hf,he,hLaw,HH⟩ := VisitCertifiedTimePairColumn.pair_column hA hK hdy hCut hk hSC hU hLip x₀ hmode depth hξ
    history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  refine ⟨e,f,hμ,hf,he,hLaw,?_⟩
  intro t ht P L B W V law α Δ D0 C0
  have hRn : R.adjoint.comp R=ContinuousLinearMap.id ℝ (Space d) := lift_isometry _ (basis_unit (0 : Fin (n+1)))
  have hn : 0<n := by
    change 0<(paddedRows (s*A) H nw g₁ g₂).length
    rw [paddedRows_length]
    omega
  have hS (v : Space d) : R.adjoint (atom (Fin.last n) v).2=0 := by
    ext i
    change (lift (basis (0:Fin (n+1)))).adjoint (atom (Fin.last n) v).2 i=0
    rw [basis_adjoint]
    change basis (Fin.last n) (0:Fin (n+1))*v i=0
    have hne : (0:Fin (n+1))≠Fin.last n := by
      intro h; have hn' := congrArg Fin.val h
      change 0=n at hn'
      omega
    simp [basis,hne]
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable
    (a_pos (A:=A) (K:=K) (by omega : 1≤K))
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hSC hU.continuous x₀ hmode))
  have hvar : 0<1-t^2 := by have h₁:=ht.1; have h₂:=ht.2; nlinarith [mul_pos h₁ (sub_pos.mpr h₂)]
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

  have hvt : ∀ y,V y=I R (Δ y) := by
    intro y
    apply Prod.ext
    · simp [V,W,B,initVel,I]
    · change -R (fitted F hgrid t ((e t).symm y).1 (R.adjoint ((e t).symm y).2)) -
        R (gradient (logDensity P (1-t^2)) (center R t y)) = (I R (Δ y)).2
      change _=R (-fitted F hgrid t ((e t).symm y).1 (R.adjoint ((e t).symm y).2)-
        gradient (logDensity P (1-t^2)) (center R t y))
      rw [map_sub,map_neg]
  have hn0 := VisitActualMovingChartControls.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode R hRn
    (fun t=>e t.val) (fun t=>he t.val t.property)
  have hI : ContDiff ℝ 3 (e t).symm := hn0.invsm ⟨t,ht⟩
  have hc : ∀z w,e t (z+atom (Fin.last n) w)=e t z+atom (Fin.last n) w :=
    fun z w=>by rw [he t ht,he t ht]; exact chart_shift F hgrid R (Fin.last n) hS t z w
  have hDShift (z : State d (n+1)) (w : Space d) : Δ (z+atom (Fin.last n) w)=Δ z := by
    have hY := inverse_atom (e t) _ (fun x=>hc x w) z
    have hCenter : center R t (z+atom (Fin.last n) w)=center R t z := by
      change z.1+0 + t • R.adjoint (z.2+(atom (Fin.last n) w).2)=_
      rw [map_add,hS,add_zero,add_zero]; rfl
    change -fitted F hgrid t ((e t).symm (z+atom (Fin.last n) w)).1
      (R.adjoint ((e t).symm (z+atom (Fin.last n) w)).2) -
      gradient (logDensity P (1-t^2)) (center R t (z+atom (Fin.last n) w))=_
    rw [hY,hCenter]
    change -fitted F hgrid t (((e t).symm z).1+0) (R.adjoint (((e t).symm z).2+(atom (Fin.last n) w).2)) -
      gradient (logDensity P (1-t^2)) (center R t z)=_
    rw [map_add,hS,add_zero,add_zero]
  have hDdiff : Differentiable ℝ Δ := by
    let h := fun z : State d (n+1)=>-fitted F hgrid t z.1 (R.adjoint z.2)
    have hh : Differentiable ℝ h := by
      have H := (hT.fderiv_right (m:=1) (by norm_num)).differentiable_one
      have HH := (ContinuousLinearMap.apply ℝ _ ((1:ℝ),(0:State d (n+1)))).differentiable.comp H
      let S := fun y : State d (n+1)=>(t,y)
      have hs : Differentiable ℝ S := (differentiable_const _).prodMk differentiable_id
      have hd := (ContinuousLinearMap.snd ℝ _ _).differentiable.comp (HH.comp hs)
      have he : h=R.adjoint ∘ Prod.snd ∘ vel T t := by
        funext y
        change h y=R.adjoint (vel (chartT F hgrid R) t y).2
        rw [chart_velocity F hgrid hforce R t y]
        change _=R.adjoint (-R _)
        rw [map_neg,show R.adjoint (R (fitted F hgrid t y.1 (R.adjoint y.2)))=_ from DFunLike.congr_fun hRn _]; rfl
      rw [he]; exact R.adjoint.differentiable.comp hd
    have hg := VisitHeatJointLogTransport.grad_diff (logDensity_contDiff P hvar 2)
    exact (hh.comp (hI.differentiable (by norm_num))).sub (hg.comp (center_diff R t))
  have hr := reference_density P hvar D0
  let m := vol d (n+1)
  let : m.IsAddHaarMeasure := by dsimp [m,vol]; infer_instance
  have hO := positive_C2_density_of_chart m (e t) (hn0.sm ⟨t,ht⟩) hI _ hf.smooth hf.pos
  have hL : ContDiff ℝ 2 (slice L t) :=
    (hO.2.1.log (fun y=>(hO.2.2 y).ne')).sub (hr.2.1.log (fun y=>(hr.2.2 y).ne'))
  have H := HH t ht
  apply H.congr_deriv
  apply integral_congr_ae; apply ae_of_all
  intro x
  apply Finset.sum_congr rfl; intro i _
  have hA := direct P hvar R hRn (Fin.last n) hS (slice L t) x Δ α (basisDir i)
  have hB := mixed R (Fin.last n) (slice L t) hL Δ hDdiff hDShift α x (basisDir i)
  dsimp only at hA hB
  change post (rdens P R t) (slice L t) B V (Xdir n i) 0 (α • Sdir n i) 0 x=_
  rw [show V=(fun y=>I R (Δ y)) from funext hvt]
  unfold post
  have Q : rdens P R t=ref P (1-t^2) D0 := rfl
  rw [Q]
  change purePart (slice L t) (ref P (1-t^2) D0) (fun y=>I R (Δ y)) (Xdir n i) 0 (α • Sdir n i) 0 x+
      bil (slice L t) (fun y=>I R (Δ y)) (Xdir n i) (α • Sdir n i) x+
      bil (slice L t) (fun y=>I R (Δ y)) (α • Sdir n i) (Xdir n i) x -
      extra (slice L t) B (Xdir n i) (α • Sdir n i) x=_
  rw [show ∀ a b c d : ℝ,a+b+c-d = (a-d)+(b+c) from fun a b c d=>by ring]
  exact congrArg₂ (·+·) hA hB
end
end ColdStartV13.VisitReducedTimePairFormula
#print axioms ColdStartV13.VisitReducedTimePairFormula.pair_column
