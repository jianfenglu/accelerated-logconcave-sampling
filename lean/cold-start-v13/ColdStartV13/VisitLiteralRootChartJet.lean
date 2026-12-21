import ColdStartV13.VisitContinuousReadoutGrowth
import ColdStartV13.GainActualForwardClock

/-! Exact spatial jets of the literal continuous root chart. The
implicit table is the same contracted table used by the source;
its higher differentiability is obtained from the pinned inverse
function theorem, not assumed from its Lipschitz bound. -/
namespace ColdStartV13.VisitLiteralRootChartJet
open MeasureTheory Set
open ColdStartV13.VisitContinuousReadoutGrowth ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonMomentStep ColdStartV13.ImplicitRowMap
open ColdStartV13.VisitGrid ColdStartV13.VisitRankOneGaussian
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GainActualForwardClock
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.Precision
open scoped NNReal BigOperators
set_option maxHeartbeats 1500000
noncomputable section

variable {p d depth : ℕ} {q L : ℝ}

theorem comparisonZ_contDiff_two (p H d : ℕ) (g₁ g₂ : ℝ) :
    ContDiff ℝ 2 (comparisonZ (p:=p) (H:=H) (d:=d) g₁ g₂) := by
  let J := lift (d:=d) (actualDirection p H g₁ g₂)
  have hp : ContDiff ℝ 2 (fun z : Input p H d => z.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hz : ContDiff ℝ 2 (fun z : Input p H d => z.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hh := ((remainder J).contDiff.comp hz).add (J.contDiff.comp hp)
  exact (readBlock (d:=d) (rootSlot p H)).contDiff.comp (by
    simpa only [J,replaceProjection_split,Function.comp_apply] using hh)

theorem rootForceRay_contDiff_two (F : Frame p q L (Space d))
    (hF : ∀ r, 0 < r → r ≤ 1 → ContDiff ℝ 2 (F.force r))
    (g₁ g₂ : ℝ) (i : Clock p) :
    ContDiff ℝ 2 (forceRay (depth:=depth) F g₁ g₂ (rootRayIndex i)) := by
  let Z := comparisonZ (p:=p) (H:=depth+1) (d:=d) g₁ g₂
  have hZ : ContDiff ℝ 2 Z := comparisonZ_contDiff_two p (depth+1) d g₁ g₂
  have hX : ContDiff ℝ 2 (fun z : Input p (depth+1) d => z.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hRight : ContDiff ℝ 2 (fun z : Input p (depth+1) d => rootRight p z.1.1 (Z z)) := by
    apply contDiff_pi.mpr
    intro j
    exact hX.add (hZ.const_smul _)
  have hTable := solve_contDiff (rootMatrix p) (fun i => F.force (rootRadius p i))
    F.root_force_lip (fun i => hF _ (rootRadius_bounds p i).1 (rootRadius_bounds p i).2)
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0) F.root_row F.root_contract
  let proj := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Clock p => Space d) i
  have hCenter := proj.contDiff.comp (hTable.comp hRight)
  have he : forceRay (depth:=depth) F g₁ g₂ (rootRayIndex i) =
      fun z => F.force (rootRadius p i) (F.rootSolve z.1.1 (Z z) i) := by
    funext z
    simp [forceRay, rootRayIndex, Frame.physicalForce, Frame.physicalCenter, radius, Z]
  rw [he]
  exact (hF _ (rootRadius_bounds p i).1 (rootRadius_bounds p i).2).comp hCenter

theorem rootReadout_contDiff_two (F : Frame p q L (Space d))
    (hF : ∀ r, 0 < r → r ≤ 1 → ContDiff ℝ 2 (F.force r))
    (g₁ g₂ v : ℝ) :
    ContDiff ℝ 2 (rootReadout (depth:=depth) F g₁ g₂ v) := by
  have hX : ContDiff ℝ 2 (fun z : Input p (depth+1) d => z.1.1) :=
    contDiff_fst.comp contDiff_fst
  exact (hX.add ((comparisonZ_contDiff_two p (depth+1) d g₁ g₂).const_smul (v/2))).add
    (ContDiff.sum (fun i _ => (rootForceRay_contDiff_two F hF g₁ g₂ i).const_smul _))

open ColdStartV13.VisitController ColdStartV13.InitialRow ColdStartV13.Quadrature ColdStartV13.QuadratureFit
theorem rootCoeff_contDiff_two {p : ℕ} (i : Clock p) : ContDiff ℝ 2 (fun v => rootCoeff p v i) := by
  unfold rootCoeff
  split
  · let P := weightedFit (gridN p) (2^p) (Pi.single (⟨i.val, by assumption⟩ : Grid (gridN p)) 1)
    let F := fun v : ℝ => ∫ x in (0:ℝ)..v, P.eval x
    have hP : ContDiff ℝ 1 (fun x : ℝ => P.eval x) := by
      induction P using Polynomial.induction_on' with
      | add f g hf hg => simpa using hf.add hg
      | monomial n a => simpa using (contDiff_const (c:=a)).mul ((contDiff_id (E:=ℝ)).pow n)
    have hF (v : ℝ) : HasDerivAt F (P.eval v) v := intervalIntegral.integral_hasDerivAt_right
      (hP.continuous.intervalIntegrable _ _) hP.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hP.continuous.continuousAt
    have hs : ContDiff ℝ 2 F := by
      rw [show (2 : WithTop ℕ∞) = 1+1 from rfl, contDiff_succ_iff_deriv]
      exact ⟨fun x => (hF x).differentiableAt,by simp,by simpa only [funext fun x => (hF x).deriv] using hP⟩
    exact (contDiff_id.div_const (4:ℝ)).neg.mul hs
  · exact contDiff_const

theorem rootReadout_joint_contDiff_two (F : Frame p q L (Space d))
    (hF : ∀ r, 0 < r → r ≤ 1 → ContDiff ℝ 2 (F.force r))
    (g₁ g₂ : ℝ) :
    ContDiff ℝ 2 (fun y : ℝ × Input p (depth+1) d => rootReadout F g₁ g₂ y.1 y.2) := by
  have hX : ContDiff ℝ 2 (fun y : ℝ × Input p (depth+1) d => y.2.1.1) :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_snd)
  exact (hX.add ((contDiff_fst.div_const (2:ℝ)).smul
    ((comparisonZ_contDiff_two p (depth+1) d g₁ g₂).comp contDiff_snd))).add
    (ContDiff.sum (fun i _ => ((rootCoeff_contDiff_two i).comp contDiff_fst).smul
      ((rootForceRay_contDiff_two F hF g₁ g₂ i).comp contDiff_snd)))

theorem actual_posterior_root_chart_jet {A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x)
    (g₁ g₂ : ℝ) (hP : 1 ≤ s*A) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    ContDiff ℝ 2 (fun y : ℝ × Input (s*A) (depth+1) d => rootReadout F g₁ g₂ y.1 y.2) ∧
    ∃ K' : NNReal, ∀ v ∈ Icc (0:ℝ) 1,
      ContDiff ℝ 2 (rootReadout (depth:=depth) F g₁ g₂ v) ∧
      ∀ z, ‖fderiv ℝ (rootReadout (depth:=depth) F g₁ g₂ v) z‖ ≤ K' := by
  intro F
  let V := scaledPotential U (a A K)
  let f := meanForce (gibbs V) V
  have hf : ContDiffOn ℝ 2 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set (Space d))) := actual_meanForce_joint_smooth hk (a_pos (A:=A) (K:=K) (by omega : 1 ≤ K)) hU hSC hLip x₀ hmode 2
  have he : F.force = f := by
    unfold F posteriorFrame ColdStartV13.ComparisonTableBounds.scheduledFrame
    generalize ColdStartV13.ComparisonTableBounds.scheduled_row_inputs hA hK hdy hCut = c
    rcases c with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hF (r : ℝ) (hr : 0 < r) (_ : r ≤ 1) : ContDiff ℝ 2 (F.force r) := by
    rw [he]
    rw [← contDiffOn_univ]
    let g : Space d → ℝ × Space d := fun y => (r,y)
    have hg : ContDiff ℝ 2 g := contDiff_const.prodMk contDiff_id
    have hmaps : MapsTo g univ (Ioi (0:ℝ) ×ˢ (univ : Set (Space d))) :=
      fun _ _ => ⟨hr,mem_univ _⟩
    change ContDiffOn ℝ 2 ((Function.uncurry f) ∘ g) univ
    exact hf.comp hg.contDiffOn hmaps
  obtain ⟨K',_,_,hLip',_⟩ := rootReadout_uniform (depth:=depth) F hP g₁ g₂
  exact ⟨rootReadout_joint_contDiff_two F hF g₁ g₂,K',fun v hv => ⟨rootReadout_contDiff_two F hF g₁ g₂ v,
    fun _ => norm_fderiv_le_of_lipschitz ℝ (hLip' v hv)⟩⟩

end
end ColdStartV13.VisitLiteralRootChartJet
