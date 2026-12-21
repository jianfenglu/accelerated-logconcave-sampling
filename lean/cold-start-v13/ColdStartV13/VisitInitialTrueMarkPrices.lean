import ColdStartV13.VisitFreshLiteralThird
import ColdStartV13.VisitLiteralTimeVelocity
namespace ColdStartV13.VisitInitialTrueMarkPrices
open Set
open ColdStartV13.GaussianSobolev ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.Quadrature
open ColdStartV13.VisitInitialPhysicalMarks ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitFreshPhysicalSplit ColdStartV13.VisitFreshThirdCalculus ColdStartV13.VisitFreshLiteralThird
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.QuadratureFit ColdStartV13.QuadratureFitTransfer ColdStartV13.QuadratureError
open ColdStartV13.ImplicitRowMap ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.Precision ColdStartV13.GibbsCurvature
open scoped ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 700000
def term {p d : ℕ} {q L : ℝ} (F : Frame p q L (V (Fin d))) (hp : 1≤p) (t : ℝ) (b : Bool) (z : P (Fin d)) :=
  match b with
  | false => -(∑ j,primitiveWeight p hp (2*t) j • F.force (rootRadius p j) (F.rootSolve z.1 z.2 j))
  | true => -fitted F hp t z.1 z.2

theorem is_mark {p d : ℕ} {q L : ℝ} (F : Frame p q L (V (Fin d))) (hp : 1≤p) (t : ℝ) (b : Bool) :
    term F hp t b = VisitInitialPhysicalMarks.read F t b ∘ twoBlock := by
  funext z
  cases b with
  | false =>
    change _=VisitInitialPhysicalMarks.read F t false (twoBlock z)
    simp only [term,VisitInitialPhysicalMarks.read,twoBlock_fst,twoBlock_snd,initialB,identityReads,ContinuousLinearMap.id_apply,
      weights_convert p hp,neg_smul,Finset.sum_neg_distrib]
    abel
  | true =>
    change _=VisitInitialPhysicalMarks.read F t true (twoBlock z)
    simp only [term,VisitInitialPhysicalMarks.read,twoBlock_fst,twoBlock_snd,(initialB_time_derivative F z.1 z.2 t).deriv]
    have h (j : Clock p) : rate p t j= -(cardPoly p hp j).eval (2*t) := by
      have hj : j.val < order (gridN p)+1 := by rw [order_gridN p hp]; exact j.isLt
      simp only [rate,dite_eq_left hj,cardPoly]
    simp only [h,neg_smul,Finset.sum_neg_distrib,fitted]

/-- A common constant on the entire physical half-clock interval for every
first, second, and third spatial derivative of BOTH the literal displacement
and its actual time derivative; the chart is not changed or rescaled. -/
theorem uniform_marks {A K s d : ℕ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (t : ℝ) (ht : t∈Icc (0:ℝ) (1/2))
    (b : Bool) (n : ℕ) (hn : 0<n) (hn3 : n≤3) (z : P (Fin d)) :
    let F := posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let C := 14680064*(q A K)⁻¹^5*a A K
    ContDiff ℝ ω (term F hp t b) ∧ ‖iteratedFDeriv ℝ n (term F hp t b) z‖≤(n.factorial:ℝ)*C*2^n := by
  intro F hp C
  let g := VisitInitialPhysicalMarks.read F t b
  have h := actual_initial_marked_jets hA hK hdy hCut hk hU hsc hLip x₀ hmode ht (twoBlock z) false hn hn3
  rw [is_mark F hp t b]
  exact ⟨(h.1 b).comp (twoBlock (ι:=Fin d)).contDiff,physical_split_to_native (n:=n) hn g (h.1 b) z h.2.1 ((h.2.2 b).1)⟩
end
end ColdStartV13.VisitInitialTrueMarkPrices
#print axioms ColdStartV13.VisitInitialTrueMarkPrices.uniform_marks
