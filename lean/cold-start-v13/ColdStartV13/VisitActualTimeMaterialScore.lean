import ColdStartV13.VisitMovingRelativeNativeScore
import ColdStartV13.VisitTimeChartContinuity
import ColdStartV13.VisitLiteralTimeVelocity
import ColdStartV13.VisitInitialReferencePDE
namespace ColdStartV13.VisitActualTimeMaterialScore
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
theorem actual_time_material_score {d A K s : ℕ} {κ : ℝ}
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
    let I := Ioo (0:ℝ) (1/2)
    ∃ e : ℝ→(State d (n+1) ≃ State d (n+1)), ∃ f : State d (n+1)→ℝ,
      μ = densityLaw ν f ∧
      (∀ t∈I, ∀ z, e t z = T (t,z)) ∧
      (∀ t∈I, μ.map (fun z => T (t,z)) = densityLaw ν (obs (e t) f)) ∧
      ∀ t∈I, ∀ z u,
        let P := gibbs (scaledPotential U (Precision.a A K))
        let ρ := fun w : ℝ×(State d (n+1)) => Real.log (obs (e w.1) f w.2)
        let S := fun w : ℝ×(State d (n+1)) => Real.log (rdens P R w.1 w.2)
        let L := fun w => ρ w-S w
        let J := fun w => -S (t,w)
        let B := initVel (logDensity P (1-t^2)) R t
        let W := fun w : State d (n+1) =>
          let v := (e t).symm w
          ((0 : Space d),-R (fitted F hgrid t v.1 (R.adjoint v.2)))
        let V := fun w => W w-B w
        let y := T (t,z)
        HasDerivAt (fun s => spaceRead L u (s,T (s,z)))
          (fderiv ℝ (fderiv ℝ J) y u (V y) - dir (fun w=>L (t,w)) (fderiv ℝ B y u) y
           - dir (div V) u y - dir (fun w=>ρ (t,w)) (fderiv ℝ V y u) y) t := by
  intro F hgrid n R T μ ν I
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
  have hR : R.adjoint.comp R = ContinuousLinearMap.id ℝ (Space d) := lift_isometry _ (basis_unit (0 : Fin (n+1)))
  let S := State d (n+1)
  have hE (t : I) : ∃ e' : S≃S, (∀ z, e' z = T (t.val,z)) ∧ ContDiff ℝ 3 e' ∧ ContDiff ℝ 3 e'.symm := by
    have ht : 2*t.val ∈ Icc (0:ℝ) 1 := by
      have hl := t.property.1
      have hu := t.property.2
      constructor <;> linarith
    obtain ⟨e',he,_,hf,hi⟩ := actual_initial_momentum_diffeomorphism_three (depth:=depth)
      hA hK hdy hCut hk hSC hU hLip x₀ hmode (2*t.val) ht
    refine ⟨rowEquiv R hR e',?_,replaceRow_smooth_three R (fun x => ⇑(e' x)) hf,replaceRow_smooth_three R (fun x => ⇑(e' x).symm) hi⟩
    intro z
    change (z.1,z.2 + R (e' z.1 (R.adjoint z.2)-R.adjoint z.2)) = _
    rw [he]
    rfl
  choose e' he' hf' hi' using hE
  classical
  let e := fun t : ℝ => if ht : t∈I then e' ⟨t,ht⟩ else Equiv.refl S
  have hh (t : ℝ) (ht : t∈I) : e t = e' ⟨t,ht⟩ := by simp [e,ht]
  have hV (t : ℝ) (ht : t∈I) : ∀ z, e t z = T (t,z) := hh t ht ▸ he' ⟨t,ht⟩
  obtain ⟨f,hμ,hf,hpos⟩ := actual_native_raw_density F depth hξ history jstep H nw time hgrid
    g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  let : ν.IsAddHaarMeasure := by dsimp [ν,vol]; infer_instance
  obtain ⟨hLaw,_⟩ := moving_density_continuity ν T hT e I isOpen_Ioo hV
    (fun t ht => hh t ht ▸ hf' ⟨t,ht⟩) (fun t ht => hh t ht ▸ hi' ⟨t,ht⟩) f hf hpos
  refine ⟨e,f,hμ,hV,?_,?_⟩
  · intro t ht
    change (rawLaw _ _ _ _ _ _ _ _ _ _ _ _ _).map _ = _
    rw [hμ,show (fun z : S => T (t,z))=⇑(e t) from funext (fun z => (hV t ht z).symm)]
    exact hLaw t ht
  · intro t ht z u P ρ Sref L J B W V y
    let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable
      (a_pos (A:=A) (K:=K) (by omega : 1 ≤ K))
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hSC hU.continuous x₀ hmode))
    have hu : 0<1-t^2 := by obtain ⟨ht₀,ht₁⟩ := ht; nlinarith [mul_pos ht₀ (sub_pos.mpr ht₁)]
    have hEq : adv T (e t) t = W := funext (fun w => chart_velocity F hgrid hforce R t ((e t).symm w))
    have h := time_score T hT e I isOpen_Ioo hV
      (fun t ht => hh t ht ▸ hf' ⟨t,ht⟩) (fun t ht => hh t ht ▸ hi' ⟨t,ht⟩)
      f hf hpos P R hR t ht hu z u
    dsimp only at h
    rw [hEq] at h
    exact h
end
end ColdStartV13.VisitActualTimeMaterialScore
#print axioms ColdStartV13.VisitActualTimeMaterialScore.actual_time_material_score
