import ColdStartV13.VisitStackAnalyticNearIdentity
import ColdStartV13.VisitStackNativeLeaves
import ColdStartV13.VisitScaledInitialStack
import ColdStartV13.VisitScaledLocalStack
import ColdStartV13.VisitStackScheduleNativeProbe
import ColdStartV13.VisitStackBoundedAnalyticLeaf
import ColdStartV13.VisitStackAllInitialDerivatives
import ColdStartV13.VisitStackAllLocalDerivatives

namespace ColdStartV13.VisitStackBoundedRealized
open Set ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitGrid ColdStartV13.VisitInitialFejerSupport
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackNativeLeaves
open ColdStartV13.VisitScaledInitialStack ColdStartV13.VisitScaledLocalStack
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitStackAnalyticFibreChart
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitStackAnalyticNearIdentity ColdStartV13.VisitStackScheduleNativeProbe
open ColdStartV13.VisitStackScheduledRoutedBudget
open ColdStartV13.VisitStackBoundedAnalyticLeaf ColdStartV13.VisitStackBoundedTriangular
open ColdStartV13.VisitStackBoundedJetLinear ColdStartV13.VisitStackFiniteJetEnvelope
open ColdStartV13.VisitStackAllInitialDerivatives ColdStartV13.VisitStackAllLocalDerivatives
open ColdStartV13.VisitInitialMarkedClock
open scoped ContDiff NNReal
noncomputable section
variable {d n : ℕ}
local notation "E" => V (Fin d)
local notation "Y" => E×E
local notation "S" => E×Y

/-- Upgrade all literal realized offline comparison charts to
analytic in both directions using the same raw force expressions
and scheduled smallness at each physical Gaussian block. -/
theorem realized_bounded {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s)
    (hCut : B^2≤K) {U : E→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    {R : Radii n} {P : Program E n}
    (hP : Realized (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P) (k : ℕ) :
    BoundedFibres k P := by
  let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
  let hp := (scheduled_row_inputs hB hK hdy hCut).1
  let q := Precision.q B K
  let a := Precision.a B K
  let C := 3*14680064*q⁻¹^9*a
  have hq := (scheduled_row_inputs hB hK hdy hCut).2.1
  have hq₁ := (scheduled_row_inputs hB hK hdy hCut).2.2.1.trans (by norm_num : (1/2:ℝ)≤1)
  have ha : 0<a := Precision.a_pos (by omega)
  have hC : 0≤C := by dsimp [C]; positivity
  have hbudget : C*(2+2*(0:ℝ))≤1/4 :=
    by simpa only [Nat.cast_zero,C,q,a] using (actual_budget hB hK hdy hCut (n:=0) (Nat.zero_le K)).1
  have hsmall : C≤1/2 := by linarith
  induction hP with
  | root v hv f hf =>
    let Δ := fun y : E×E=> -(∑ j,primitiveWeight (s*B) hp v j •
      F.force (rootRadius (s*B) j) (F.rootSolve y.1 y.2 j))
    have hPrice (z : E×E) := initial_displacement_price hB hK hdy hCut hk hU hsc hLip x₀ hmode v hv z
    have hd (z : E×E) : ‖fderiv ℝ Δ z‖≤1/2 := by
      have h := (hPrice z).2
      have hh : q⁻¹^5≤q⁻¹^9 := pow_le_pow_right₀ ((one_le_inv₀ hq).2 hq₁) (by norm_num)
      have hA := mul_le_mul (show (2*14680064:ℝ)≤3*14680064 by norm_num) hh
        (by positivity) (by norm_num)
      exact (h.trans (mul_le_mul_of_nonneg_right hA ha.le)).trans hsmall
    have hb : Bounded Δ k := initial_all_derivatives hB hK hdy hCut hk hU hsc hLip x₀ hmode v hv k
    obtain ⟨e,he,hE,hI,hEB,hIB⟩ := analytic_leaf Δ (hPrice 0).1 hd hb
    exact .root (v/2) f e (fun z=>by rw [he z,hf z]; dsimp [Δ,F,hp]; abel) hE hI hEB hIB
  | @append n R P hP r hr hr₁ u b c f hf ih =>
    let φ := fun z : S=>correction F hr hr₁ u z.1 (r⁻¹ • z.2)
    let L : Y→L[ℝ]Y := r • ContinuousLinearMap.id ℝ Y
    let Δ := L ∘ φ
    obtain ⟨hφ,hD⟩ := scaled_pair_displacement hB hK hdy hCut hk hr hr₁ hU hsc hLip x₀ hmode u
    have hfD : ContDiff ℝ ω Δ := L.contDiff.comp hφ
    have hL : ‖L‖≤1 := by
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_of_nonneg hr.le]
      exact (mul_le_of_le_one_right hr.le ContinuousLinearMap.norm_id_le).trans hr₁
    have hd (z : S) : ‖fderiv ℝ Δ z‖≤1/2 := by
      have h := (L.hasFDerivAt.comp z ((hφ.differentiable (by simp) z).hasFDerivAt)).fderiv
      change fderiv ℝ Δ z=L.comp (fderiv ℝ φ z) at h
      rw [h]
      exact (opNorm_comp_le _ _).trans
        (((mul_le_mul hL (hD z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)).trans hsmall)
    let g := scaledCorrection F hr hr₁ u (0:E)
    let D : S→L[ℝ]S := r⁻¹ • ContinuousLinearMap.id ℝ S
    have hCmp : φ = g ∘ D := by
      funext z
      change correction F hr hr₁ u z.1 (r⁻¹ • z.2) =
        correction F hr hr₁ u (0+r • (r⁻¹ • z.1)) (r⁻¹ • z.2)
      rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,zero_add]
    have hg (j : ℕ) (hj : 0<j) (z : S) :=
      scheduled_scaled_pair_all_derivatives hB hK hdy hCut hk hr hr₁ hU hsc hLip x₀ hmode 0 u z hj
    let σ := r*(q^2/2)
    let H : ℕ→ℝ := fun j=>j.factorial*(a*rowBound (s*B) q*(16*r)^j*σ/σ^j)*(3:ℝ)^j
    have hgB : Bounded g k := finite_positive_orders g H (fun j hj z=>(hg j hj z).2) k
    have hg₀ : ContDiff ℝ ω g := (hg 1 (by decide) 0).1
    have hφB : Bounded φ k := hCmp ▸ comp g D hg₀ D.contDiff hgB (linear D k)
    have hΔB : Bounded Δ k := comp L φ L.contDiff hφ (linear L k) hφB
    obtain ⟨e₀,he₀,hE,hI,hEB,hIB⟩ := analytic_leaf Δ hfD hd hΔB
    let M : Y≃Y := ⟨fun b=>r • b,fun b=>r⁻¹ • b,
      fun b=>inv_smul_smul₀ hr.ne' b,fun b=>smul_inv_smul₀ hr.ne' b⟩
    let e (x : E) := M.trans ((e₀ x).trans M.symm)
    have hIn : ContDiff ℝ ω (fun z : S=>(z.1,r • z.2)) :=
      contDiff_fst.prodMk (contDiff_snd.const_smul _)
    have hE' : ContDiff ℝ ω (fun z : S=>e z.1 z.2) := by
      change ContDiff ℝ ω (fun z : S=>r⁻¹ • e₀ z.1 (r • z.2))
      exact (hE.comp hIn).const_smul r⁻¹
    have hI' : ContDiff ℝ ω (fun z : S=>(e z.1).symm z.2) := by
      change ContDiff ℝ ω (fun z : S=>r⁻¹ • (e₀ z.1).symm (r • z.2))
      exact (hI.comp hIn).const_smul r⁻¹
    let O : Y→L[ℝ]Y := r⁻¹ • ContinuousLinearMap.id ℝ Y
    let In : S→L[ℝ]S := (ContinuousLinearMap.fst ℝ E Y).prod
      (r • ContinuousLinearMap.snd ℝ E Y)
    have hEB' : Bounded (fun z : S=>e z.1 z.2) k := by
      change Bounded (O ∘ ((fun z : S=>e₀ z.1 z.2) ∘ In)) k
      exact comp O _ O.contDiff (hE.comp In.contDiff) (linear O k)
        (comp _ In hE In.contDiff hEB (linear In k))
    have hIB' : Bounded (fun z : S=>(e z.1).symm z.2) k := by
      change Bounded (O ∘ ((fun z : S=>(e₀ z.1).symm z.2) ∘ In)) k
      exact comp O _ O.contDiff (hI.comp In.contDiff) (linear O k)
        (comp _ In hI In.contDiff hIB (linear In k))
    refine .block ih b c f e ?_ hE' hI' hEB' hIB'
    intro z
    change r⁻¹ • e₀ z.1 (r • z.2)=f z
    have hh := he₀ (z.1,r • z.2)
    change e₀ z.1 (r • z.2)=r • z.2+r • correction F hr hr₁ u z.1 (r⁻¹ • (r • z.2)) at hh
    rw [hh,smul_add,inv_smul_smul₀ hr.ne',inv_smul_smul₀ hr.ne',hf]

#print axioms realized_bounded
end
end ColdStartV13.VisitStackBoundedRealized
