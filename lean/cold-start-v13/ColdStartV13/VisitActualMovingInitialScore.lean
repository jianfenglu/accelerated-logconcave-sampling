import ColdStartV13.VisitRootMomentumThirdJet
import ColdStartV13.VisitFullArrayThirdChart
import ColdStartV13.VisitMovingDensityScore
import ColdStartV13.VisitMovingFullArray
import ColdStartV13.VisitInitialMomentumTimeThirdJet
import ColdStartV13.VisitActualMixedArrayDensity
import Mathlib.MeasureTheory.Group.Measure
namespace ColdStartV13.VisitActualMovingInitialScore
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitObservedPhaseDensityEnvelope
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open Set ColdStartV13.VisitActualMixedArrayDensity ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.GibbsCurvature ColdStartV13.Precision
open ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitMovingFullArray ColdStartV13.VisitMovingDensityScore
open ColdStartV13.GainActualForwardClock ColdStartV13.ForceMixing
open scoped ENNReal Topology

noncomputable section
set_option maxHeartbeats 1500000

private theorem intrinsic_haar {m d : ℕ} (Q : Space d →L[ℝ] ArraySpace m d) :
    ((volume : Measure (Joint (Space d))).prod (volume : Measure (Complement Q))).IsAddHaarMeasure := by
  let : (volume : Measure (Joint (Space d))).IsAddHaarMeasure := inferInstance
  let : (volume : Measure (Complement Q)).IsAddHaarMeasure := inferInstance
  let : SFinite (volume : Measure (Joint (Space d))) := inferInstance
  let : SFinite (volume : Measure (Complement Q)) := inferInstance
  let : MeasurableAdd (Joint (Space d)) := inferInstance
  let : MeasurableAdd (Complement Q) := inferInstance
  exact Measure.prod.instIsAddHaarMeasure _ _

theorem actual_moving_initial_score {d A K s : ℕ} {κ : ℝ}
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
    let μ := phaseLaw F depth ξ history (jstep+1)
    let ρ := μ.map (Prod.swap : Space d×Space d → Space d×Space d)
    let n := (paddedRows (s*A) H nw g₁ g₂).length
    let tags := actualMixedTags H time g₁ g₂ paths
    let η := reduced (paddedCoeff (s*A) H nw g₁ g₂) ζ
    let e := spareCompletion η
    let β := precisionGain p
    let j := Fin.last n
    let a := spareGain e j β
    let Q₁ := lift (d:=d) e
    let Q := lift (d:=d) (observedColumn e j β)
    let hQ := actual_mixed_observed_isometry (d:=d) H nw hgrid g₁ g₂ ζ hζ₀ hζ₁ hp
    let G := stdGaussian (Space d)
    let O := fun z : (Space d×Space d)×(Realization d×Space d) =>
      let y := attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) z.1.1
        (taggedArray tags z.2.1,z.2.2)
      (WithLp.toLp 2 (z.1.2,Q.adjoint y),remComp Q hQ y)
    let μchart := (ρ.prod ((baseMeasure d).prod G)).map O
    let R := lift (d:=d) (basis (0 : Fin (n+1)))
    let ν := (volume : Measure (Joint (Space d))).prod (volume : Measure (Complement Q))
    let T := timeRow Q R hQ (initialMomentumAt F hgrid)
    ∃ g : ℝ×(Joint (Space d)×Complement Q) → ℝ,
      (∀ t∈Ioo (0:ℝ) 1, μchart.map (fun y => T (t,y)) = densityLaw ν (fun y => g (t,y))) ∧
      (∀ t∈Ioo (0:ℝ) 1, ∀ y, ContDiffAt ℝ 2 g (t,y) ∧ 0<g (t,y) ∧
        ContDiffAt ℝ 1 (fun w : ℝ×(Joint (Space d)×Complement Q) =>
          fderiv ℝ (fun u => Real.log (g (w.1,u))) w.2) (t,y)) ∧
      (∀ t∈Ioo (0:ℝ) 1, ∀ z, DifferentiableAt ℝ (fun s =>
        fderiv ℝ (fun u => Real.log (g (s,u))) (T (s,z))) t) := by
  intro F hgrid μ ρ n tags η e β j a Q₁ Q hQ G O μchart R ν T
  have hR : R.adjoint.comp R = ContinuousLinearMap.id ℝ (Space d) := lift_isometry _ (basis_unit (0 : Fin (n+1)))
  let S := Joint (Space d)×Complement Q
  let D := Ioo (0:ℝ) 1
  have hE (t : D) : ∃ e' : S ≃ S, (∀ z, e' z = T (t.val,z)) ∧ ContDiff ℝ 3 e' ∧ ContDiff ℝ 3 e'.symm := by
    obtain ⟨e',he,_,hf,hi⟩ := actual_initial_momentum_diffeomorphism_three (depth:=depth)
      hA hK hdy hCut hk hSC hU hLip x₀ hmode t.val ⟨t.2.1.le,t.2.2.le⟩
    exact ⟨intrinsicRow Q R hQ hR e',intrinsic_eq_timeRow Q R hQ hR _ _ e' he,
      intrinsicRow_third_jets Q R hQ hR e' hf hi⟩
  choose e' he' hf' hi' using hE
  classical
  let eT := fun t : ℝ => if ht : t∈D then e' ⟨t,ht⟩ else Equiv.refl S
  have hh (t : ℝ) (ht : t∈D) : eT t = e' ⟨t,ht⟩ := by simp [eT,ht]
  have hm := actual_mixed_array_density F depth hξ history jstep H nw time hgrid
    g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  change ∃ f, μchart = densityLaw ν f ∧ ContDiff ℝ 2 f ∧ (∀ y,0<f y) ∧
    ∃ C > (0:ℝ), ∀ y, ‖fderiv ℝ f y‖ ≤ C*(1+‖y‖)*f y at hm
  obtain ⟨f,hLaw,hf,hP,_⟩ := hm
  let : ν.IsAddHaarMeasure := intrinsic_haar Q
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
  have hs : ContDiff ℝ 3 T := timeRow_C3 Q R hQ _ (initialMomentumAt_contDiff_three F hgrid
    (fun i => hD _ (rootRadius_bounds (s*A) i).1))
  have hV (t : ℝ) (ht : t∈D) : ∀ z, eT t z = T (t,z) := hh t ht ▸ he' ⟨t,ht⟩
  have hm' := moving_density_score ν T hs eT D isOpen_Ioo hV (fun t ht => hh t ht ▸ hf' ⟨t,ht⟩)
    (fun t ht => hh t ht ▸ hi' ⟨t,ht⟩) f hf hP
  dsimp only at hm'
  refine ⟨_,?_,hm'.2⟩
  intro t ht
  have hhF : (fun y : S => T (t,y)) = ⇑(eT t) := funext (fun y => (hV t ht y).symm)
  rw [hLaw,hhF]
  exact hm'.1 t ht
end
end ColdStartV13.VisitActualMovingInitialScore
#print axioms ColdStartV13.VisitActualMovingInitialScore.actual_moving_initial_score

