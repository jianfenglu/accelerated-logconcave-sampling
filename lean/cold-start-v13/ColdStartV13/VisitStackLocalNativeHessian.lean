import ColdStartV13.VisitStackLocalBankMatch
import ColdStartV13.VisitStackTestedPullback

namespace ColdStartV13.VisitStackLocalNativeHessian
open Set Finset MeasureTheory
open ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianConvolution ColdStartV13.GaussianPosterior
open ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitStackLocalRawBank ColdStartV13.VisitStackLocalWeighted
open ColdStartV13.VisitStackLocalBankMatch ColdStartV13.VisitStackTestedPullback
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.VisitClockMarkPolynomial ColdStartV13.VisitInverseScoreBanks
open ColdStartV13.ForceMixing ColdStartV13.VisitScheduledInverseScore
open scoped ContDiff
noncomputable section

/-- True local v13 primitive, after the actual radius normalization.
The derivative with respect to an arbitrary fixed-observation
probe uses the very same native W/G readout and same comparison-cube
curvatures. The r lost on the derivative probe cancels the r in the
proved weighted raw bank, not a radius minimum. -/
theorem physical_rows {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (u : Times) (b : Bool)
    {X J : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X] [Fintype J]
    (e : OrthonormalBasis J ℝ X) (α : X→Triple (Fin d)) (x : X)
    (hα : DifferentiableAt ℝ α x) (w : Triple (Fin d)) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let P := physicalPack (d:=d) r
    let Y := physicalReadRows F hr hr1 0 (pairWeights p r q L u)
    let H := fun v=>∑ j : Cube p,smoothHessian μ (R (.inl j)) (Y (P (α x)) (.inl j))
      (WithLp.toLp 2 v) (WithLp.toLp 2 v)
    let Wt := fun v=>Real.sqrt (blockReference (fun k=>H k/a) v)
    let g₀ := fun y : Triple (Fin d) => includeBlock (some b)
      (onePair b (correction F hr hr1 u y.1 (r⁻¹ • y.2)))
    (‖fderiv ℝ g₀ (α x) w‖^2≤(priceC q*(a*r))^2*(Wt (P w))^2) ∧
      hsSq e (fderiv ℝ (fun t=>fderiv ℝ g₀ (α t) w) x)≤
      9*(priceC q*a)^2*‖fderiv ℝ α x‖^2*(Wt (P w))^2 := by
  intro p a q L F μ R P Y H Wt g₀
  let g : VisitLocalAugmentedReadoutJets.Joint (Fin d)→VisitLocalAugmentedReadoutJets.Joint (Fin d) := includeBlock (some b) ∘ (fun z=>Y z (.inr b))
  have hEq : g₀=g∘P := by
    funext z
    change includeBlock (some b) (onePair b (correction F hr hr1 u z.1 (r⁻¹ • z.2))) =
      includeBlock (some b) (Y (P z) (.inr b))
    rw [physical_local_read]
  have hsource := (actual_local_raw_banks hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode 0 u b
    (P (α x))).1
  have hSmooth : ContDiff ℝ 2 g := hsource.of_le (by norm_num)
  have h := physical_local_weighted hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode 0 u b (P (α x))
  have hDg : ‖fderiv ℝ g (P (α x)) (P w)‖^2≤(priceC q*(a*r))^2*(Wt (P w))^2 :=
    h.1 (P w)
  refine ⟨?_,?_⟩
  · rw [hEq]
    have hD := (((hSmooth.differentiable (by norm_num)) (P (α x))).hasFDerivAt.comp (α x)
      P.hasFDerivAt).fderiv
    simpa only [hD,comp_apply] using hDg
  · rw [hEq,pointwise_probe P g hSmooth w α hα]
    let C := P.comp (fderiv ℝ α x)
    have hp := h.2 e C (P w)
    have hp' : hsSq e (((ContinuousLinearMap.apply ℝ (VisitLocalAugmentedReadoutJets.Joint (Fin d)) (P w)).comp
      (fderiv ℝ (fderiv ℝ g) (P (α x)))).comp C)≤‖C‖^2*(priceC q*(a*r))^2*(Wt (P w))^2 := hp
    have hC : ‖C‖≤(3*r⁻¹)*‖fderiv ℝ α x‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (physicalPack_norm hr) (norm_nonneg _))
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hC 2) (sq_nonneg (priceC q*(a*r)))) (sq_nonneg (Wt (P w)))
    rw [comp_assoc]
    refine hp'.trans (hm.trans_eq ?_)
    field_simp [hr.ne']; ring

#print axioms physical_rows
end
end ColdStartV13.VisitStackLocalNativeHessian
