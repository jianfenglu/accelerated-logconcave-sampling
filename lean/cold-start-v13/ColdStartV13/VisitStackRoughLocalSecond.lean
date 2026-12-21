import ColdStartV13.VisitStackPureLocalSecondPrice
import ColdStartV13.VisitStackBlockReferenceCap
import ColdStartV13.VisitStackProjectedJet

namespace ColdStartV13.VisitStackRoughLocalSecond
open Set Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.ForceMixing
open ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitStackLocalNativeHessian ColdStartV13.VisitStackLocalBankMatch
open ColdStartV13.VisitStackPureLocalRowPrice ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.VisitStackBlockReferenceCap ColdStartV13.VisitStackProjectedJet
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "S" => Triple (Fin d)

/-- The actual weighted local derivative may also test the
propagated non-pure correction. The exact comparison-cube curvature
cap gives the ambient operator estimate; stored row radius is
still canceled and no basis cardinality is charged. -/
theorem rough_local {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : E→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (u : Times) (b : Bool)
    {X I : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X] [Fintype I]
    (e : OrthonormalBasis I ℝ X) (α : X→S) (x : X) (hα : DifferentiableAt ℝ α x) (w : S) :
    let a := Precision.a B K
    let q := Precision.q B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let g := fun y : S=>includeBlock (some b) (onePair b (correction F hr hr1 u y.1 (r⁻¹ • y.2)))
    hsSq e (r • fderiv ℝ (fun y=>fderiv ℝ g (α y) w) x)≤
      81*(priceC q*a)^2*(Fintype.card (Cube (s*B)):ℝ)*‖fderiv ℝ α x‖^2*‖w‖^2 := by
  intro a q F g
  let μ := gibbs (scaledPotential U a)
  let H := localGram F hr hr1 μ u (α x)
  let P : S→L[ℝ]VisitLocalAugmentedReadoutJets.Joint (Fin d) := physicalPack r
  let G := fun j : Fin d→ℝ=>H (WithLp.toLp 2 j) (WithLp.toLp 2 j)
  let M := (Fintype.card (Cube (s*B)):ℝ)
  have ha : 0<a := Precision.a_pos (by omega)
  have hQ := scheduled_row_inputs hB hK hdy hCut
  have hqp : 0<q := hQ.2.1
  have hqh : q≤1/2 := hQ.2.2.1
  have hL : 2≤(Precision.bits B K s:ℝ) := hQ.2.2.2.1
  have hCurv (v : Fin d→ℝ) :
      0≤G v ∧ G v/a≤M*‖WithLp.toLp 2 v‖^2 := by
    let z : E := WithLp.toLp 2 v
    let Y := physicalReadRows F hr hr1 0 (pairWeights (s*B) r q (Precision.bits B K s) u)
    have hRow (i : Cube (s*B)) :
        0≤smoothHessian μ (physicalClockRadius (s*B) q (Precision.bits B K s) r (.inl i))
          (Y (P (α x)) (.inl i)) z z ∧
        smoothHessian μ (physicalClockRadius (s*B) q (Precision.bits B K s) r (.inl i))
          (Y (P (α x)) (.inl i)) z z≤a*‖z‖^2 := by
      have hq₂ : q^2≤1/2 := by nlinarith [sq_nonneg q]
      have hi := scale_bounds (p:=s*B) (sq_pos_of_pos hqp) hq₂ hL i
      let ρ := physicalClockRadius (s*B) q (Precision.bits B K s) r (.inl i)
      have hρ : 0<ρ := mul_pos hr hi.1
      have hρ' : ρ≤1 := (mul_le_mul_of_nonneg_left hi.2 hr.le).trans_eq (mul_one r) |>.trans hr1
      have hκ : 0<κ := by linarith
      have hh := (v13_normalized_posterior_curvature hk ha hρ hρ' hsc (hU.differentiable one_ne_zero)
        hLip x₀ hmode).2.1 (Y (P (α x)) (.inl i)) z
      exact ⟨(show 0≤a/(κ+a)*‖z‖^2 by positivity).trans hh.1,hh.2⟩
    change 0≤H z z ∧ H z z/a≤M*‖z‖^2
    rw [localGram_read]
    refine ⟨sum_nonneg (fun i _=>(hRow i).1),(div_le_iff₀ ha).2 ?_⟩
    have hh := sum_le_sum (fun i (_ : i ∈ Finset.univ)=>(hRow i).2)
    exact hh.trans_eq (by simp [M]; ring)
  have hR : 0≤blockReference (fun j=>G j/a) (P w) :=
    blockReference_nonneg _ (fun j=>div_nonneg (hCurv j).1 ha.le) _
  have hM : blockReference (fun j=>G j/a) (P w)≤M*‖P w‖^2 :=
    reference_bound _ (fun j=>(hCurv j).2) (P w)
  let G₁ : (Fin d→ℝ)→ℝ := fun j=>∑ i : Cube (s*B),smoothHessian μ
    (physicalClockRadius (s*B) q (Precision.bits B K s) r (.inl i))
    (physicalReadRows F hr hr1 0 (pairWeights (s*B) r q (Precision.bits B K s) u)
      (P (α x)) (.inl i)) (WithLp.toLp 2 j) (WithLp.toLp 2 j)
  have eG : G₁=G := funext fun j=>(localGram_read F hr hr1 μ u (α x) (WithLp.toLp 2 j)).symm
  let D := fderiv ℝ (fun y=>fderiv ℝ g (α y) w) x
  have h := (physical_rows hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u b e α x hα w).2
  change hsSq e D≤9*(priceC q*a)^2*‖fderiv ℝ α x‖^2*
    (Real.sqrt (blockReference (fun j=>G₁ j/a) (P w)))^2 at h
  rw [eG,Real.sq_sqrt hR] at h
  have hp : ‖P w‖≤(3*r⁻¹)*‖w‖ := (P.le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (physicalPack_norm hr) (norm_nonneg _))
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans_eq (mul_pow _ _ 2)
  have hM' := hM.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hUp := h.trans (mul_le_mul_of_nonneg_left hM' (by positivity))
  change hsSq e (r • D)≤_
  rw [scale_hs]
  refine (mul_le_mul_of_nonneg_left hUp (sq_nonneg _)).trans_eq ?_
  field_simp [hr.ne']; ring

#print axioms rough_local
end
end ColdStartV13.VisitStackRoughLocalSecond
