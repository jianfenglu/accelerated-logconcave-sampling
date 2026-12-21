import ColdStartV13.VisitStackLocalNativeHessian
import ColdStartV13.VisitStackColumnCurvature

namespace ColdStartV13.VisitStackPureLocalRowPrice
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
open scoped ContDiff
noncomputable section
variable {d p : ℕ} {q L r : ℝ}
local notation "E" => V (Fin d)
local notation "S" => Triple (Fin d)

/-- The original sum of actual posterior Hessians at the comparison
cube for a primitive row. The normalizing a is present in the
tested-bank reference but not in the manuscript's total H_* itself. -/
def localGram (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (μ : Measure E) (u : Times) (x : S) :
    E→L[ℝ]E→L[ℝ]ℝ :=
  let Y := physicalReadRows F hr hr1 0 (pairWeights p r q L u)
  ∑ j : Cube p, fderiv ℝ (fderiv ℝ (ColdStartV13.GaussianConvolution.smoothedPotential μ
    (physicalClockRadius p q L r (.inl j)))) (Y (physicalPack r x) (.inl j))

theorem localGram_read (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (μ : Measure E) (u : Times) (x : S) (z : E) :
    localGram F hr hr1 μ u x z z =
      ∑ j : Cube p,smoothHessian μ (physicalClockRadius p q L r (.inl j))
        (physicalReadRows F hr hr1 0 (pairWeights p r q L u) (physicalPack r x) (.inl j)) z z := by
  unfold localGram smoothHessian
  simp only [_root_.sum_apply]

/-- First tested derivative of the literal local W/G row on the
same spatial vector in all three read slots. No dependence on the
smallest radius of the path enters: the native forward r cancels
the coordinate rescaling squared. -/
theorem local_first {B K s : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : E→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (u : Times) (b : Bool)
    (x : S) (c : ℝ×(ℝ×ℝ)) (z : E) :
    let a := Precision.a B K
    let q := Precision.q B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := localGram F hr hr1 μ u x
    let φ := fun y : S=>includeBlock (some b) (onePair b (correction F hr hr1 u y.1 (r⁻¹ • y.2)))
    ‖fderiv ℝ φ x (scalarTriple c z)‖^2≤
      (priceC q)^2*a*(c.1^2+c.2.1^2+c.2.2^2)*H z z := by
  intro a q F μ H φ
  let e := stdOrthonormalBasis ℝ ℝ
  let P := physicalPack (d:=d) r
  let G := fun j : Fin d→ℝ=>H (WithLp.toLp 2 j) (WithLp.toLp 2 j)
  have ha : 0<a := Precision.a_pos (by omega)
  have h := (physical_rows hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u b
    e (fun _ : ℝ=>x) 0 (differentiableAt_const x) (scalarTriple c z)).1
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
    let y := physicalReadRows F hr hr1 0 (pairWeights (s*B) r q (Precision.bits B K s) u) (P x) (.inl i)
    have hP : 0<ρ := mul_pos hr hρ
    have hP' : ρ≤1 := (mul_le_of_le_one_right hr.le hρ').trans hr1
    have hκ : 0<κ := by linarith
    have hh := (v13_normalized_posterior_curvature hk ha hP hP' hsc
      (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 y (WithLp.toLp 2 j)
    exact (show 0≤a/(κ+a)*‖WithLp.toLp 2 j‖^2 by positivity).trans hh.1
  let G₁ : (Fin d→ℝ)→ℝ := fun j=>∑ i : Cube (s*B),
    smoothHessian μ (physicalClockRadius (s*B) q (Precision.bits B K s) r (.inl i))
      (physicalReadRows F hr hr1 0 (pairWeights (s*B) r q (Precision.bits B K s) u)
        (P x) (.inl i)) (WithLp.toLp 2 j) (WithLp.toLp 2 j)
  have eG : G₁=G := funext fun j=>(localGram_read F hr hr1 μ u x (WithLp.toLp 2 j)).symm
  change ‖fderiv ℝ φ x (scalarTriple c z)‖^2 ≤
    (priceC q*(a*r))^2*(Real.sqrt (blockReference (fun j=>G₁ j/a) (P (scalarTriple c z))))^2 at h
  rw [eG,Real.sq_sqrt hR] at h
  have hNorm : blockReference (fun j=>G j/a) (P (scalarTriple c z)) =
      r⁻¹^2*(c.1^2+c.2.1^2+c.2.2^2)*H z z/a := by
    unfold blockReference
    rw [←Finset.sum_div]
    exact congrArg (fun t=>t/a) (physical_column_gram r H c z)
  have hExact :
      (priceC q*(a*r))^2 * blockReference (fun j=>G j/a) (P (scalarTriple c z)) =
        (priceC q)^2*a*(c.1^2+c.2.1^2+c.2.2^2)*H z z := by
    rw [hNorm]
    field_simp [hr.ne',ha.ne']
  exact h.trans_eq hExact

#print axioms local_first
end
end ColdStartV13.VisitStackPureLocalRowPrice
