import ColdStartV13.VisitScaledInitialStack
import ColdStartV13.VisitStackFiniteJetEnvelope
import ColdStartV13.VisitInitialPhysicalMarks

namespace ColdStartV13.VisitStackAllInitialDerivatives

open Set Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.VisitInitialFejerSupport
open ColdStartV13.VisitController ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitFreshPhysicalSplit ColdStartV13.VisitFreshThirdCalculus
open ColdStartV13.VisitFreshLiteralThird ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitInitialMarkedClock ColdStartV13.VisitInitialPhysicalMarks
open ColdStartV13.VisitInitialSupportedPhysicalMarks ColdStartV13.VisitStackFiniteJetEnvelope
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTensorPadding
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowTaylor
open scoped ContDiff NNReal
noncomputable section

variable {d : ℕ}

theorem finite_positive_orders {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X→Y)
    (A : ℕ→ℝ) (hA : ∀ k,0<k→∀ x,‖iteratedFDeriv ℝ k f x‖≤A k) (n : ℕ) :
    Bounded f n := by
  let C := 1+∑ k∈Finset.range (n+1),|A k|
  have hn : 0≤∑ k∈Finset.range (n+1),|A k| := Finset.sum_nonneg fun j _=>abs_nonneg _
  refine ⟨C,by dsimp [C];linarith,?_⟩
  intro k hk hk' x
  have hM : k ∈ Finset.range (n+1) := by simp;omega
  have hS : |A k|≤∑ j∈Finset.range (n+1),|A j| :=
    Finset.single_le_sum (fun j _=>abs_nonneg (A j)) hM
  exact (hA k hk x).trans ((le_abs_self _).trans (hS.trans (by dsimp [C];linarith)))

/-- The literal original root displacement has finite global envelopes
for every finite derivative order. The uncompressed arbitrary-order
radius budget is retained instead of extending the n≤3 price. -/
theorem initial_all_derivatives {A K s : ℕ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (v : ℝ) (hv : v∈Icc (0:ℝ) 1) (n : ℕ) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let Δ := fun y : V (Fin d)×V (Fin d) => -(∑ j,primitiveWeight p hp v j • F.force (rootRadius p j)
      (F.rootSolve y.1 y.2 j))
    Bounded Δ n := by
  intro p F hp Δ
  let t := v/2
  let q := Precision.q A K
  let a := Precision.a A K
  let w := weights p t
  let C : ℕ→ℝ := fun j=>a*rowBound p q*(16:ℝ)^j*(1/2)/(1/2:ℝ)^j
  have ht : t∈Icc (0:ℝ) (1/2) := ⟨by dsimp [t];linarith [hv.1],by dsimp [t];linarith [hv.2]⟩
  obtain ⟨_,hq,hq2,_,_,_,_⟩ := scheduled_row_inputs hA hK hdy hCut
  have hw (b : Bool) : ∑ j,|w b j|≤rowBound p q := weights_row hp hq (hq2.trans (by norm_num)) ht b
  let g := VisitInitialPhysicalMarks.read F t false
  have hEq : Δ = (g ∘ twoBlock) := by
    funext y
    have ht' : 2*t=v := by dsimp [t]; ring
    change Δ y = VisitInitialPhysicalMarks.read F t false (twoBlock y)
    simp only [VisitInitialPhysicalMarks.read,twoBlock_fst,twoBlock_snd,initialB,identityReads,ContinuousLinearMap.id_apply,ht']
    dsimp only [Δ,p]
    simp only [weights_convert (s*A) hp,neg_smul,Finset.sum_neg_distrib]
    abel
  refine finite_positive_orders Δ (fun j => j.factorial*C j*(2:ℝ)^j) ?_ n
  intro j hj z
  obtain ⟨hY,hcap⟩ := scheduled_initial_read_rows_jets hA hK hdy hCut hk hU hsc hLip
    x₀ hmode w hw (twoBlock z) false hj
  have he : g=(fun y=>Y F w y (.inr false)) := funext (VisitInitialPhysicalMarks.actual F t false)
  have hg : ContDiff ℝ ω g := by rw [he]; exact contDiff_pi.mp hY (.inr false)
  have hR := (hcap.2 false).1
  change allSplits (padTensor (rowEmbedding false j)
    (mixedCoeff (jet (fun y => Y F w y (.inr false)) (twoBlock z) j))) (C j) at hR
  rw [←he] at hR
  rw [hEq]
  exact physical_split_to_native hj g hg z hcap.1 hR

#print axioms initial_all_derivatives
end
end ColdStartV13.VisitStackAllInitialDerivatives
