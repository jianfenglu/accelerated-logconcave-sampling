import ColdStartV13.VisitStackPureLocalRowPrice
import ColdStartV13.VisitStackColumnCurvature

namespace ColdStartV13.VisitStackPureLocalSecondPrice
open Set Finset MeasureTheory
open ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.ForceMixing
open ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitStackLocalNativeHessian ColdStartV13.VisitStackLocalBankMatch
open ColdStartV13.VisitStackColumnCurvature ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.VisitStackPureLocalRowPrice
open scoped ContDiff
noncomputable section
variable {d p : ℕ} {q L r : ℝ}
local notation "E" => V (Fin d)
local notation "S" => Triple (Fin d)

theorem local_second {B K s : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : E→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (u : Times) (b : Bool)
    {X J : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X] [Fintype J]
    (e : OrthonormalBasis J ℝ X) (α : X→S) (x : X) (hα : DifferentiableAt ℝ α x)
    (c : ℝ×(ℝ×ℝ)) (z : E) :
    let a := Precision.a B K
    let q := Precision.q B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := localGram F hr hr1 μ u (α x)
    let φ := fun y : S=>includeBlock (some b) (onePair b (correction F hr hr1 u y.1 (r⁻¹ • y.2)))
    hsSq e (r • fderiv ℝ (fun y=>fderiv ℝ φ (α y) (scalarTriple c z)) x)≤
      9*(priceC q)^2*a*‖fderiv ℝ α x‖^2*(c.1^2+c.2.1^2+c.2.2^2)*H z z := by
  intro a q F μ H φ
  let P := physicalPack (d:=d) r
  let G := fun j : Fin d→ℝ=>H (WithLp.toLp 2 j) (WithLp.toLp 2 j)
  have ha : 0<a := Precision.a_pos (by omega)
  have h := (physical_rows hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u b
    e α x hα (scalarTriple c z)).2
  have hR : 0≤blockReference (fun j=>G j/a) (P (scalarTriple c z)) := by
    unfold G
    apply blockReference_nonneg
    intro j
    apply div_nonneg _ ha.le
    rw [localGram_read]
    apply Finset.sum_nonneg
    intro i _
    let ρ := physicalClockRadius (s*B) q (Precision.bits B K s) r (.inl i)
    have hschedule := scheduled_row_inputs hB hK hdy hCut
    have hq : 0<q := hschedule.2.1
    have hq' : q≤1/2 := hschedule.2.2.1
    have hL : 2≤(Precision.bits B K s:ℝ) := hschedule.2.2.2.1
    have hq₂ : q^2≤1/2 := by nlinarith [sq_nonneg q]
    obtain ⟨hρ,hρ'⟩ := scale_bounds (p:=s*B) (sq_pos_of_pos hq) hq₂ hL i
    let y := physicalReadRows F hr hr1 0 (pairWeights (s*B) r q (Precision.bits B K s) u) (P (α x)) (.inl i)
    have hP : 0<ρ := mul_pos hr hρ
    have hP' : ρ≤1 := (mul_le_of_le_one_right hr.le hρ').trans hr1
    have hκ : 0<κ := by linarith
    have hh := (v13_normalized_posterior_curvature hk ha hP hP' hsc
      (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 y (WithLp.toLp 2 j)
    exact (show 0≤a/(κ+a)*‖WithLp.toLp 2 j‖^2 by positivity).trans hh.1
  let G₁ : (Fin d→ℝ)→ℝ := fun j=>∑ i : Cube (s*B),
    smoothHessian μ (physicalClockRadius (s*B) q (Precision.bits B K s) r (.inl i))
      (physicalReadRows F hr hr1 0 (pairWeights (s*B) r q (Precision.bits B K s) u)
        (P (α x)) (.inl i)) (WithLp.toLp 2 j) (WithLp.toLp 2 j)
  have eG : G₁=G := funext fun j=>(localGram_read F hr hr1 μ u (α x) (WithLp.toLp 2 j)).symm
  change hsSq e (fderiv ℝ (fun y=>fderiv ℝ φ (α y) (scalarTriple c z)) x)≤
    9*(priceC q*a)^2*‖fderiv ℝ α x‖^2*
      (Real.sqrt (blockReference (fun j=>G₁ j/a) (P (scalarTriple c z))))^2 at h
  rw [eG,Real.sq_sqrt hR] at h
  have hNorm : blockReference (fun j=>G j/a) (P (scalarTriple c z)) =
      r⁻¹^2*(c.1^2+c.2.1^2+c.2.2^2)*H z z/a := by
    unfold blockReference
    rw [←Finset.sum_div]
    exact congrArg (fun t=>t/a) (physical_column_gram r H c z)
  let D := fderiv ℝ (fun y=>fderiv ℝ φ (α y) (scalarTriple c z)) x
  have hscale : hsSq e (r • D)=r^2*hsSq e D := by
    unfold hsSq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  change hsSq e (r • D)≤_
  rw [hscale]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg r)).trans_eq ?_
  rw [hNorm]
  field_simp [hr.ne',ha.ne']

#print axioms local_second
end
end ColdStartV13.VisitStackPureLocalSecondPrice
