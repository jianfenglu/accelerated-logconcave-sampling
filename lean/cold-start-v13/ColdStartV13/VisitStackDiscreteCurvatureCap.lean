import ColdStartV13.VisitStackPureGlobalFirst
import ColdStartV13.VisitStackAmbientCount

namespace ColdStartV13.VisitStackDiscreteCurvatureCap
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.VisitStackAmbientCount
open ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitLocalAugmentedReadoutJets
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitStackLocalBankMatch
open ColdStartV13.VisitStackPureGlobalFirst ColdStartV13.VisitStackPureInitialRowPrice
open ColdStartV13.VisitStackPureLocalRowPrice ColdStartV13.VisitInitialFejerSupport
open scoped ContDiff
noncomputable section
variable {d p n : ℕ} {q L : ℝ}
local notation "E" => V (Fin d)

theorem actual_hessian_cap {U : E→ℝ} {κ a r : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : Differentiable ℝ U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (x z : E) :
    smoothHessian (gibbs (scaledPotential U a)) r x z z≤a*‖z‖^2 :=
  ((v13_normalized_posterior_curvature hk ha hr hr1 hsc hU hLip x₀ hmode).2.1 x z).2

/-- The exact discrete portion along one original chronology is
bounded by a times the actual row count. No rate or score hypothesis
is required, and this norm bound holds pointwise in every input tape. -/
theorem native_discrete_cap {U : E→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hq : 0<q) (hq' : q≤1/2) (hL : 2≤L)
    (hU : Differentiable ℝ U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (F : Frame p q L E)
    {R : Radii n} {H : Reads E n→E→ℝ}
    (hD : DiscreteH F (gibbs (scaledPotential U a)) R H) (x : Reads E n) (w : E) :
    H x w≤((Fintype.card (Clock p):ℝ)+(n:ℝ)*(Fintype.card (Cube p):ℝ))*a*‖w‖^2 := by
  let M := a*‖w‖^2
  have hM : 0≤M := by dsimp [M]; positivity
  induction hD with
  | root =>
    let xx : E×E := x
    change initialGram F (gibbs (scaledPotential U a)) xx w w≤_
    rw [initialGram_read]
    have hh : (∑ j ∈ activeRoots p,smoothHessian (gibbs (scaledPotential U a)) (rootRadius p j)
          (F.rootSolve xx.1 xx.2 j) w w) ≤ ((activeRoots p).card:ℝ)*M := by
      calc
        _ ≤ ∑ _j ∈ activeRoots p,M := by
          apply sum_le_sum
          intro j _
          have hr := rootRadius_bounds p j
          exact actual_hessian_cap hk ha hr.1 hr.2 hU hsc hLip x₀ hmode _ w
        _ = _ := by simp
    have hc : ((activeRoots p).card:ℝ)≤Fintype.card (Clock p) := by
      exact_mod_cast Finset.card_le_univ (activeRoots p)
    exact (hh.trans (mul_le_mul_of_nonneg_right hc hM)).trans_eq (by push_cast; dsimp [M]; ring)
  | @append n R H hD r hr hr1 u ih =>
    let μ := gibbs (scaledPotential U a)
    let Y := physicalReadRows F hr hr1 0 (pairWeights p r q L u)
    have hh : (∑ j : Cube p,smoothHessian μ (physicalClockRadius p q L r (.inl j))
        (Y (physicalPack r x.2) (.inl j)) w w) ≤ (Fintype.card (Cube p):ℝ)*M := by
      calc
        _ ≤ ∑ _j : Cube p,M := by
          apply sum_le_sum
          intro j _
          have hq₂ : q^2≤1/2 := by nlinarith [sq_nonneg q]
          obtain ⟨ho,hh⟩ := scale_bounds (p:=p) (sq_pos_of_pos hq) hq₂ hL j
          have hρ : 0<physicalClockRadius p q L r (.inl j) := mul_pos hr ho
          have hρ' : physicalClockRadius p q L r (.inl j)≤1 := (mul_le_of_le_one_right hr.le hh).trans hr1
          exact actual_hessian_cap hk ha hρ hρ' hU hsc hLip x₀ hmode _ w
        _ = _ := by simp
    change H x.1 w+localGram F hr hr1 μ u x.2 w w≤_
    rw [localGram_read]
    exact (add_le_add (ih x.1) hh).trans_eq (by push_cast; dsimp [M]; ring)

/-- Uniform schedule price of precisely the discrete part, with
the actual path length bound and no count left as a parameter. -/
theorem scheduled_discrete_cap {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s)
    (hCut : A^2≤K) (hn : n≤K) {U : E→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a)
    (hU : Differentiable ℝ U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (F : Frame (s*A) (Precision.q A K) (↑(Precision.bits A K s)) E)
    {R : Radii n} {H : Reads E n→E→ℝ}
    (hD : DiscreteH F (gibbs (scaledPotential U a)) R H) (x : Reads E n) (w : E) :
    H x w≤21*(Precision.q A K)⁻¹^2*a*‖w‖^2 := by
  have hQ := scheduled_row_inputs hA hK hdy hCut
  have h := native_discrete_cap hk ha hQ.2.1 hQ.2.2.1 hQ.2.2.2.1 hU hsc hLip x₀ hmode F hD x w
  have hCount := comparison_tape_count hA hK hdy hCut hn
  have hCount' : ((Fintype.card (Clock (s*A)):ℝ)+(n:ℝ)*(Fintype.card (Cube (s*A)):ℝ))
      ≤21*(Precision.q A K)⁻¹^2 := by
    nlinarith only [hCount,show 0≤(n:ℝ) by positivity]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCount' ha.le) (sq_nonneg ‖w‖))

#print axioms scheduled_discrete_cap
#print axioms native_discrete_cap
end
end ColdStartV13.VisitStackDiscreteCurvatureCap
