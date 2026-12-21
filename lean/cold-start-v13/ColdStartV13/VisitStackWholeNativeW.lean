import ColdStartV13.VisitStackPureGlobalFirst
import ColdStartV13.VisitStackMixedEnergy

namespace ColdStartV13.VisitStackWholeNativeW
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackNativeLeaves ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitStackMixedCorrection ColdStartV13.VisitStackMixedEnergy
open ColdStartV13.VisitStackFlatRows ColdStartV13.VisitStackScalarRouting
open ColdStartV13.VisitStackScalarColumn ColdStartV13.VisitStackPureGlobalFirst
open ColdStartV13.VisitStackRawObservedEquation ColdStartV13.VisitScheduledInverseScore
open scoped NNReal ContDiff
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

/-- Unconditional numerical first tested lift W on the true native
chronological chart, using the discrete comparison part of the
manuscript H_* and the original (not rescaled-output) W. The causal
coupling is absorbed once, after a single scalar route price. -/
theorem all_rows {B K s n : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : E→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (R : Radii n) (P : Program E n) (hs : smooth 1 P)
    (hP : Realized (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P)
    {T : NNReal} (hR : unitRadii R) (hw : weightsOk (scaled R P))
    (hb : mixedBlocks T R P) (cap : (T:ℝ)*(2+2*(n:ℝ))≤1/4) :
    let q₀ := Precision.q B K
    let a := Precision.a B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    ∃ H : Reads E n→E→ℝ,DiscreteH F μ R H ∧
      ∀ (x : E) (z : Array E n) (t : E) (v : Array ℝ n),
        let p := scaled R P
        let S := forward R
        let Z := routed (Lx p) ((La p).comp S) ((Lb p).comp S) (observedArray P) (x,z)
        let J := fderiv ℝ (fun w=>observedArray P (x,w)) z
        let V₀ := colArray v t
        ‖flatten (d:=d) (J V₀-V₀)‖^2 ≤
          24*(2*(n:ℝ)+1)*(priceC q₀)^2*a*(2+2*(n:ℝ))^2*‖v‖^2*H Z t := by
  intro q₀ a F μ
  obtain ⟨H,hH,hn,hFirst⟩ :=
    native_first hB hK hdy hCut hk hU hsc hLip x₀ hmode R P hs hP
  refine ⟨H,hH,?_⟩
  intro x z t v p S Z J V₀
  let D := fderiv ℝ (primitive R P) Z
  let c := scalarRead R P v
  have hW := native_forward R P hR hs hw hb cap x z V₀
  have hCol :
      ((La p).comp S+(Lb p).comp S) V₀=colReads c t := by
    have e : (La p).comp S+(Lb p).comp S=(La p+Lb p).comp S := by ext w; rfl
    rw [e]
    exact pure_route_column R P v t
  change ‖flatten (d:=d) (J V₀-V₀)‖^2≤
    4*(2*(n:ℝ)+1)*‖flatten (d:=d) (D (((La p).comp S+(Lb p).comp S) V₀))‖^2 at hW
  rw [hCol] at hW
  have hPrice := hFirst Z t c
  have hC := pow_le_pow_left₀ (norm_nonneg c) (scalarRead_bound R P hR hw v) 2
  rw [mul_pow] at hC
  have ha : 0<a := Precision.a_pos (by omega)
  have hp : 0≤6*(priceC q₀)^2*a := by positivity
  have hMain := hPrice.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hC hp) (hn Z t))
  refine hW.trans ((mul_le_mul_of_nonneg_left hMain (by positivity)).trans_eq ?_)
  ring

#print axioms all_rows
end
end ColdStartV13.VisitStackWholeNativeW
