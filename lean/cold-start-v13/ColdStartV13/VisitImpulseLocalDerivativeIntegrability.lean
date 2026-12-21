import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.SmoothGibbsCurvature
import Mathlib.MeasureTheory.Function.L2Space

/-! Qualitative L² needed by the cutoff for the derivative of the
literal score. Its price comes from the original finite input row;
there is no moment assumption on an unobserved independent G. -/
namespace ColdStartV13.VisitImpulseLocalDerivativeIntegrability
open Set MeasureTheory ProbabilityTheory Finset InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.SmoothGibbsCurvature ColdStartV13.CurvatureBridge
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

theorem columns (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    {Y:Type*} [MeasurableSpace Y] (μ:Measure Y)
    (xₐ:Y→E) (S:Y→(E→L[ℝ]E)) (hS:∀v:E,Measurable (fun y=>S y v))
    (hfinite:(∫⁻y,ENNReal.ofReal (∑k,
      let b:=stdOrthonormalBasis ℝ E
      smoothHessian (gibbs (scaledPotential C.U C.a)) r (xₐ y)
        (S y (b k)) (S y (b k))) ∂μ)<⊤) :
    ∀v:E,MemLp (fun y=>S y v) 2 μ := by
  let b:=stdOrthonormalBasis ℝ E
  let P:=gibbs (scaledPotential C.U C.a)
  let m:=C.a/(C.κ+C.a)
  let H:=fun y k=>smoothHessian P r (xₐ y) (S y (b k)) (S y (b k))
  have hm:0<m:=div_pos C.pars.1 (add_pos_of_nonneg_of_pos (zero_le_one.trans C.hk) C.pars.1)
  have lower(y:Y)(k:Fin (Module.finrank ℝ E)):m*‖S y (b k)‖^2≤H y k :=
    ((v13_normalized_posterior_curvature C.hk C.pars.1 hr hr1 C.hsc
      (C.hU.differentiable (by norm_num)) C.hlip C.x₀ C.hmode).2.1 (xₐ y) (S y (b k))).1
  have hn(y:Y)(k:Fin (Module.finrank ℝ E)):0≤H y k:=(mul_nonneg hm.le (sq_nonneg _)).trans (lower y k)
  have hs(k:Fin (Module.finrank ℝ E)):MemLp (fun y=>S y (b k)) 2 μ:=by
    apply (memLp_two_iff_integrable_sq_norm (hS (b k)).aestronglyMeasurable).2
    refine ⟨(hS (b k)).norm.pow_const 2 |>.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _=>sq_nonneg _))).mpr ?_⟩
    have hH(y:Y):‖S y (b k)‖^2≤m⁻¹*(∑l,H y l):=by
      rw [←div_eq_inv_mul]
      exact (le_div_iff₀ hm).2 ((mul_comm _ m).le.trans
        ((lower y k).trans (Finset.single_le_sum (f:=H y) (fun l _=>hn y l) (Finset.mem_univ k))))
    refine (lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal (hH y))).trans_lt ?_
    simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr hm.le)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite
  intro v
  have he:(fun y=>S y v)=fun y=>∑k,(b.repr v k) • S y (b k):=by
    funext y
    conv_lhs=>rw [←b.sum_repr v]
    simp only [map_sum,map_smul]
  rw [he]
  exact memLp_finsetSum _ (fun k _=>(hs k).const_smul (b.repr v k))

end
end ColdStartV13.VisitImpulseLocalDerivativeIntegrability
#print axioms ColdStartV13.VisitImpulseLocalDerivativeIntegrability.columns
