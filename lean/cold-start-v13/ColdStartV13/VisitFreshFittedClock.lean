import ColdStartV13.VisitFreshActualPairChart
import ColdStartV13.VisitFreshOrbitEnergy
open Set MeasureTheory ProbabilityTheory Real
namespace ColdStartV13.VisitFreshFittedClock
open ColdStartV13.GaussianSobolev ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitLocalAugmentedReadoutJets
open ColdStartV13.VisitGrid
open scoped ContDiff
noncomputable section
variable {d p : ℕ} {q L r : ℝ}
abbrev W (d : ℕ) := V (Fin d)×V (Fin d)
def coord (b : Bool) {X : Type*} (z : X×X) : X := if b then z.2 else z.1
def clock (b terminal : Bool) (F : Frame p q L (V (Fin d))) (hr : 0<r) (hr1 : r≤1)
    (x : V (Fin d)) (u : ℝ) (z : W d) : V (Fin d) :=
  coord b (WithLp.ofLp (localClock terminal F hr hr1 x u (WithLp.toLp 2 z)))

theorem smooth_core (F : Frame p q L (V (Fin d))) (hr : 0<r) (hr1 : r≤1) (b terminal : Bool)
    (x : V (Fin d)) (u : ℝ)
    (hY : ContDiff ℝ ω (physicalClockRows terminal F hr hr1 x u))
    (hv : ContDiff ℝ ω (fun v=>localVelocity terminal F hr hr1 x u v b)) :
    let Φ := clock b terminal F hr hr1 x
    let dΦ := fun z=>deriv (fun v=>Φ v z) u
    ContDiff ℝ ω (Φ u) ∧ ContDiff ℝ ω dΦ ∧ ∀ z,HasDerivAt (fun v=>Φ v z) (dΦ z) u := by
  intro Φ dΦ
  let P := fun z : W d=>threeBlock ((0 : V (Fin d)),z)
  have hP' : ContDiff ℝ ω (fun z : W d=>((0 : V (Fin d)),z)) := contDiff_const.prodMk contDiff_id
  have hP : ContDiff ℝ ω P := (threeBlock (ι:=Fin d)).contDiff.comp hP'
  let Y := physicalClockRows terminal F hr hr1 x u
  have hc : ContDiff ℝ ω (fun z : W d=>coord b z) := by
    cases b
    · exact contDiff_fst
    · exact contDiff_snd
  have hread : Φ u = fun z=>coord b z + Y (P z) (.inr b) := by
    funext z
    have h := actual_augmented_clock_readouts terminal F hr hr1 x u (P z)
    cases b
    · have hh := h.1
      simp only [P,threeBlock_none,threeBlock_W,threeBlock_G,smul_zero,add_zero] at hh
      change (localClock terminal F hr hr1 x u _).fst = z.1+Y (P z) (.inr false)
      change Y (P z) (.inr false)=(localClock terminal F hr hr1 x u (WithLp.toLp 2 z)).fst-z.1 at hh
      rw [hh];abel
    · have hh := h.2
      simp only [P,threeBlock_none,threeBlock_W,threeBlock_G,smul_zero,add_zero] at hh
      change (localClock terminal F hr hr1 x u _).snd = z.2+Y (P z) (.inr true)
      change Y (P z) (.inr true)=(localClock terminal F hr hr1 x u (WithLp.toLp 2 z)).snd-z.2 at hh
      rw [hh];abel
  have hVel : dΦ=(fun z=>localVelocity terminal F hr hr1 x u (P z) b) := by
    funext z
    cases b <;> simp only [dΦ,Φ,clock,coord,localClock,localVelocity,P,threeBlock_none,threeBlock_W,threeBlock_G,
      smul_zero,add_zero,WithLp.ofLp_toLp,Bool.false_eq_true,ite_false,ite_true]
  refine ⟨?_,?_,?_⟩
  · rw [hread]
    exact hc.add ((contDiff_pi.mp hY (.inr b)).comp hP)
  · rw [hVel]
    exact hv.comp hP
  · intro z
    cases b
    · exact (actual_wClock_hasDerivAt terminal F hr hr1 x u (WithLp.toLp 2 z)).differentiableAt.hasDerivAt
    · exact (fittedG_hasDerivAt F hr hr1 u (x,z)).differentiableAt.hasDerivAt
set_option maxHeartbeats 1800000 in
theorem rows {B K s d : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (b terminal : Bool) (x : V (Fin d))
    {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let Φ := clock b terminal F hr hr1 x
    let dΦ := fun z=>deriv (fun v=>Φ v z) u
    ContDiff ℝ ω (Φ u) ∧ ContDiff ℝ ω dΦ ∧ ∀ z,HasDerivAt (fun v=>Φ v z) (dΦ z) u := by
  intro F
  exact smooth_core F hr hr1 b terminal x u
    (scheduled_augmented_clock_row_jets_with_smooth hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode terminal x hu 0 none (n:=1) (by decide)).1
    ((scheduled_clock_velocity_jets hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode terminal x hu 0 none (n:=1) (by decide)).1 b)
#print axioms rows
end
end ColdStartV13.VisitFreshFittedClock
