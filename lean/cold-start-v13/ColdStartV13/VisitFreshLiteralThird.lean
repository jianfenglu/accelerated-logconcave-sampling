import ColdStartV13.VisitInitialPhysicalMarks
import ColdStartV13.VisitFreshPhysicalSplit
import ColdStartV13.VisitFreshThirdCalculus
import ColdStartV13.VisitRootMomentumInverse
namespace ColdStartV13.VisitFreshLiteralThird
open Set
open ColdStartV13.GaussianSobolev ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.Quadrature
open ColdStartV13.VisitInitialPhysicalMarks ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitFreshPhysicalSplit ColdStartV13.VisitFreshThirdCalculus
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.QuadratureFit ColdStartV13.QuadratureFitTransfer ColdStartV13.QuadratureError
open ColdStartV13.ImplicitRowMap ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.Precision ColdStartV13.GibbsCurvature
open scoped ContDiff BigOperators
noncomputable section
theorem weights_convert (p : ℕ) (hp : 1≤p) (v : ℝ) (j : Clock p) :
    initialWeight p v j = -primitiveWeight p hp v j := by
  unfold initialWeight primitiveWeight
  have hj : j.val < order (gridN p)+1 := by rw [order_gridN p hp];exact j.isLt
  simp only [dite_eq_left hj,neg_mul]

/-- Literal third center/tape derivative under the ordinary product norm,
for the true Fejér B in the exact original C¹ potential. No assumption on
a chart, an inverse, or a third derivative. -/
theorem actual_initial_third {A K s d : ℕ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1)
    (z : P (Fin d)) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let B := fun y : P (Fin d) => y.2 -
      ∑ j, primitiveWeight p hp v j • F.force (rootRadius p j) (F.rootSolve y.1 y.2 j)
    ‖iteratedFDeriv ℝ 3 B z‖ ≤ 704643072*(q A K)⁻¹^5*a A K := by
  intro p F hp B
  let t := v/2
  have ht : t∈Icc (0:ℝ) (1/2) := ⟨by dsimp [t];linarith [hv.1],by dsimp [t]; linarith [hv.2]⟩
  let g := VisitInitialPhysicalMarks.read F t false
  let C := 14680064*(q A K)⁻¹^5*a A K
  have h := actual_initial_marked_jets hA hK hdy hCut hk hU hsc hLip x₀ hmode ht (twoBlock z) false
    (n:=3) (by norm_num) (by norm_num)
  have hcap := physical_split_to_native (n:=3) (by norm_num) g (h.1 false) z h.2.1 ((h.2.2 false).1)
  let L := ContinuousLinearMap.snd ℝ (V (Fin d)) (V (Fin d))
  have he : B = (L : P (Fin d)→V (Fin d))+(g ∘ twoBlock) := by
    funext y
    have ht' : 2*t=v := by dsimp [t];ring
    change B y = y.2+VisitInitialPhysicalMarks.read F t false (twoBlock y)
    simp only [VisitInitialPhysicalMarks.read,twoBlock_fst,twoBlock_snd,initialB,identityReads,ContinuousLinearMap.id_apply,ht']
    dsimp only [B,F,p]
    simp only [weights_convert (s*A) hp,neg_smul,Finset.sum_neg_distrib]
    abel
  rw [he,iteratedFDeriv_add_apply L.contDiff.contDiffAt
    (((h.1 false).comp twoBlock.contDiff).of_le (by simp : (3:ℕ∞ω) ≤ ω)).contDiffAt,third_linear_zero,zero_add]
  refine hcap.trans_eq ?_
  change ((3:ℕ).factorial:ℝ)*C*2^3=_
  dsimp only [C]
  norm_num
  ring
#print axioms actual_initial_third
end
end ColdStartV13.VisitFreshLiteralThird