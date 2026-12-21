import ColdStartV13.ImplicitRowVolterra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Exact source gain ODE to signed center Volterra equation

The time rescaling to a unit parameter retains both gain-scale
factors: one in the endpoint read and one in the integrated
tangent. This is the actual scalar-axis formula in Appendix A.
-/

namespace ColdStartV13.GainAxisVolterraIdentification

open Set MeasureTheory
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Exact integration of a true scalar source gain path on a
rescaled prefix. -/
theorem rescaled_axis_observation (A Q : ℝ→E) (z : E) (h0 : A 0=z)
    {r c : ℝ} (hc : 0<c)
    (hA : ∀ t∈Icc 0 c, HasDerivAt A ((-r) • Q t) t)
    (hQ : ContinuousOn Q (Icc 0 c)) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
    A (c*u)-z=(-r*c) • ∫ v in Icc (0:ℝ) u,Q (c*v) := by
  let R := fun v : ℝ=>c*v
  have hMap : MapsTo R (Icc 0 u) (Icc 0 c) := by
    intro v hv
    exact ⟨mul_nonneg hc.le hv.1,mul_le_of_le_one_right hc.le (hv.2.trans hu.2)⟩
  have hRd (v : ℝ) : HasDerivAt R c v := by
    simpa [R] using (hasDerivAt_id v).const_mul c
  have hd (v : ℝ) (hv : v∈Icc 0 u) :
      HasDerivAt (A ∘ R) ((-r*c) • Q (c*v)) v := by
    have h := (hA (R v) (hMap hv)).scomp v (hRd v)
    simpa only [R,Function.comp_def,smul_smul,mul_comm c (-r)] using h
  have hRc : Continuous R := continuous_const.mul continuous_id
  have hQc : ContinuousOn (fun v=>Q (c*v)) (Icc 0 u) := hQ.comp hRc.continuousOn hMap
  have hC : ContinuousOn (A ∘ R) (Icc 0 u) :=
    fun t ht=>(hd t ht).continuousAt.continuousWithinAt
  have hi := (hQc.intervalIntegrable_of_Icc (μ:=volume) hu.1).smul (-r*c)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 hC
    (fun t ht=>hd t (Ioo_subset_Icc_self ht)) hi
  rw [intervalIntegral.integral_smul,intervalIntegral.integral_of_le hu.1,
    ← integral_Icc_eq_integral_Ioc] at hFTC
  simpa only [R,Function.comp_apply,mul_zero,h0] using hFTC.symm

/-- After reading the center, the exact kernel is
(-(rc)^2u,1_{[0,u]}(v)). -/
theorem rescaled_axis_center (A Q : ℝ→E) (x z : E) (h0 : A 0=z)
    {r c : ℝ} (hc : 0<c)
    (hA : ∀ t∈Icc 0 c,HasDerivAt A ((-r) • Q t) t)
    (hQ : ContinuousOn Q (Icc 0 c)) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
    (x+(r*c*u) • A (c*u))-(x+(r*c*u) • z) =
      (-(r*c)^2*u) • ∫ v in Icc (0:ℝ) u,Q (c*v) := by
  have hFTC := rescaled_axis_observation A Q z h0 hc hA hQ u hu
  calc
    _ = (r*c*u) • (A (c*u)-z) := by rw [smul_sub]; abel
    _ = (-(r*c)^2*u) • ∫ v in Icc (0:ℝ) u,Q (c*v) := by
      rw [hFTC,smul_smul]
      congr 1
      ring

end
end ColdStartV13.GainAxisVolterraIdentification
