import ColdStartV13.VisitTerminalBlockPrice
import ColdStartV13.VisitFreshLiteralThird
import ColdStartV13.VisitScaledActualReadStage

namespace ColdStartV13.VisitTerminalRootPrice
open Set
open ColdStartV13.GaussianSobolev ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitInitialPhysicalMarks ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitFreshPhysicalSplit ColdStartV13.VisitFreshThirdCalculus
open ColdStartV13.VisitFreshLiteralThird ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GibbsCurvature ColdStartV13.Precision
open scoped ContDiff NNReal BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- The true initial read displacement is globally small in the
same center/tape product coordinates used for the subsequent stack. -/
theorem initial_displacement_second {A K s d : ℕ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1)
    (z : P (Fin d)) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let Δ := fun y : P (Fin d) => -(∑ j,primitiveWeight p hp v j • F.force (rootRadius p j)
      (F.rootSolve y.1 y.2 j))
    ContDiff ℝ ω Δ ∧ ‖iteratedFDeriv ℝ 2 Δ z‖ ≤ 8*14680064*(q A K)⁻¹^5*a A K := by
  intro p F hp Δ
  let t := v/2
  have ht : t ∈ Icc (0:ℝ) (1/2) := ⟨by dsimp [t]; linarith [hv.1],by dsimp [t]; linarith [hv.2]⟩
  let g := VisitInitialPhysicalMarks.read F t false
  let D := 14680064*(q A K)⁻¹^5*a A K
  have h := actual_initial_marked_jets hA hK hdy hCut hk hU hsc hLip x₀ hmode ht (twoBlock z) false
    (n:=2) (by norm_num) (by norm_num)
  have hcap := physical_split_to_native (n:=2) (by norm_num) g (h.1 false) z h.2.1 ((h.2.2 false).1)
  have hEq : Δ = (g ∘ twoBlock) := by
    funext y
    have ht' : 2*t=v := by dsimp [t]; ring
    change Δ y = VisitInitialPhysicalMarks.read F t false (twoBlock y)
    simp only [VisitInitialPhysicalMarks.read,twoBlock_fst,twoBlock_snd,initialB,identityReads,ContinuousLinearMap.id_apply,ht']
    dsimp only [Δ,p]
    simp only [weights_convert (s*A) hp,neg_smul,Finset.sum_neg_distrib]
    abel
  have htwo : ContDiff ℝ ω (twoBlock (ι:=Fin d)) := (twoBlock (ι:=Fin d)).contDiff
  refine ⟨hEq ▸ (h.1 false).comp htwo,?_⟩
  rw [hEq]
  refine hcap.trans_eq ?_
  change ((2:ℕ).factorial:ℝ)*D*2^2=_
  dsimp only [D]
  norm_num
  ring

open ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitTerminalBlockPrice
theorem raw_root {A K s d : ℕ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1)
    :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let Δ := fun y : P (Fin d) => -(∑ j,primitiveWeight p hp v j • F.force (rootRadius p j)
      (F.rootSolve y.1 y.2 j))
    ContDiff ℝ ω Δ ∧ Price Δ (D A K hK) (3*D A K hK) := by
  intro p F hp Δ
  have h (z:P (Fin d)) := ColdStartV13.VisitScaledInitialStack.initial_displacement_price hA hK hdy hCut hk hU hsc hLip x₀ hmode v hv z
  have h₂ (z:P (Fin d)) := initial_displacement_second hA hK hdy hCut hk hU hsc hLip x₀ hmode v hv z
  have hq := scheduled_row_inputs hA hK hdy hCut
  have hh : 1≤(q A K)⁻¹ := (one_le_inv₀ hq.2.1).2 (hq.2.2.1.trans (by norm_num))
  have hpow : (q A K)⁻¹^5≤(q A K)⁻¹^9 := pow_le_pow_right₀ hh (by decide)
  have ha := Precision.a_pos (A:=A) (K:=K) (by omega)
  have hm := mul_le_mul_of_nonneg_right hpow ha.le
  have hs := (h 0).1.differentiable (by simp)
  refine ⟨(h 0).1,hs,lipschitzWith_of_nnnorm_fderiv_le hs (fun z=>?_),
    lipschitzWith_of_nnnorm_fderiv_le ((h 0).1.fderiv_right (m:=1) (by simp)).differentiable_one (fun z=>?_)⟩
  · apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ Δ z‖ ≤ VisitTerminalBlockPrice.size A K
    apply (h z).2.trans
    unfold VisitTerminalBlockPrice.size; nlinarith only [hm,mul_nonneg (pow_nonneg (inv_nonneg.mpr hq.2.1.le) 9) ha.le]
  · apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (fderiv ℝ Δ) z‖≤3*VisitTerminalBlockPrice.size A K
    rw [second_norm]; apply (h₂ z).2.trans
    unfold VisitTerminalBlockPrice.size; nlinarith only [hm,mul_nonneg (pow_nonneg (inv_nonneg.mpr hq.2.1.le) 9) ha.le]
#print axioms raw_root

end
end ColdStartV13.VisitTerminalRootPrice

