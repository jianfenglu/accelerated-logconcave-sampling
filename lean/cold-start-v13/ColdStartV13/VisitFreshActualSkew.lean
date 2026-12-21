import ColdStartV13.VisitFreshSkewEnergy
import ColdStartV13.GainSkewFlow
namespace ColdStartV13.VisitFreshActualSkew
open MeasureTheory ProbabilityTheory Real Set InnerProductSpace
open ColdStartV13.GainSkewRegularity ColdStartV13.GainSkewC1 ColdStartV13.GainSkewScalar
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.VisitFreshSkewEnergy
open private inner_integrable from ColdStartV13.KineticRefreshCurrent
open scoped RealInnerProductSpace NNReal ENNReal
noncomputable section
section
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
theorem work_le (γ : Measure Ω) {X Y : Ω→H} (hX : MemLp X 2 γ) (hY : MemLp Y 2 γ) :
    (∫ a, inner ℝ (X a) (Y a) ∂γ) ≤ sqrt (∫ a, ‖X a‖^2 ∂γ)*sqrt (∫ a, ‖Y a‖^2 ∂γ) := by
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two (μ:=γ)
    (f:=fun a=>‖X a‖) (g:=fun a=>‖Y a‖) (.of_forall fun _=>norm_nonneg _) (.of_forall fun _=>norm_nonneg _)
    (by simpa using hX.norm) (by simpa using hY.norm)
  apply (integral_mono (inner_integrable γ hX hY) (hX.norm.integrable_mul hY.norm) (fun a=>
    (le_abs_self _).trans (abs_real_inner_le_norm _ _))).trans
  change (∫ a, ‖X a‖*‖Y a‖ ∂γ) ≤ _
  simpa only [Real.rpow_two,←Real.sqrt_eq_rpow] using hc
end
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
/-- The signed local estimate: on the actual two-row Gaussian skew tape,
the signed residual is controlled by the same-tape value and time-derivative
residuals, not by a pointwise bound on D_V D. -/
theorem actual_skew_work {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (x : E) (δ : ℝ) :
    let F := scaledPotential U a
    let μ := gibbs F
    let γ := (stdGaussian E).prod (stdGaussian E)
    ∃ A : E×E→ℝ→E, ∃ φ : E≃E, (∀ w,φ w=A (x,w) s) ∧
      (∀ p,A p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (A p)
        (-r • axisForce μ F r p.1 t (A p t)) (Icc 0 s) t) ∧
      let M := fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>A (y,w) s) x))
      let V := fun p : E×E=>δ • (M p.1 p.2, meanForce μ F r x-axisForce μ F r x s (φ p.1))
      ∀ D Δ dD : E×E→H, ContDiff ℝ 1 D → ContDiff ℝ 1 Δ →
        (∀ p,Δ p=dD p-fderiv ℝ D p (V p)) →
        Integrable (fun p=>‖inner ℝ (D p) (Δ p)‖*‖V p‖) γ →
        Integrable (fun p=>‖fderiv ℝ (fun y=>inner ℝ (D y) (Δ y)) p‖*‖V p‖) γ →
        MemLp Δ 2 γ → MemLp dD 2 γ → MemLp D 2 γ → MemLp (fun p=>fderiv ℝ Δ p (V p)) 2 γ →
        (∫ p, ‖Δ p‖^2 ∂γ) ≤ sqrt (∫ p, ‖Δ p‖^2 ∂γ)*sqrt (∫ p, ‖dD p‖^2 ∂γ) +
          sqrt (∫ p, ‖D p‖^2 ∂γ)*sqrt (∫ p, ‖fderiv ℝ Δ p (V p)‖^2 ∂γ) := by
  intro F μ γ
  obtain ⟨A,hA,_,_,hu⟩ := v13_scalar_skew_is_c1 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
  obtain ⟨φ,hφ,_,_,_,_,h⟩ := hu s (right_mem_Icc.mpr hs.le) x
  refine ⟨A,φ,hφ,hA,?_⟩
  intro M V D Δ dD hD hΔ hAut hi hi' hd hdt hD2 hVΔ
  have he : V = fun p : E×E=> δ • (M p.1 p.2,-(axisForce μ F r x s (φ p.1)-meanForce μ F r x)) := by
    funext p; simp only [V,neg_sub]
  have hc : Continuous V := by rw [he]; exact (h δ).1.continuous
  have hstat (g : E×E→ℝ) (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) :
      ∫ p, fderiv ℝ g p (V p) ∂γ = 0 := by
    apply weak_stationarity_C1 γ V hc _ g hg hsupp
    intro f hf hf'
    rw [he]
    exact (h δ).2 f hf hf'
  exact (skew_energy γ V hc.measurable hstat D Δ dD hD hΔ hAut hi hi' hd hdt hD2 hVΔ).le.trans
    (add_le_add (work_le γ hd hdt) (work_le γ hD2 hVΔ))
#print axioms actual_skew_work
#print axioms work_le
end
end ColdStartV13.VisitFreshActualSkew

