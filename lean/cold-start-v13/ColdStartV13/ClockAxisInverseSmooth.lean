import ColdStartV13.GainSkewAllOrders
import ColdStartV13.GainForwardClock
import ColdStartV13.GainActualForwardClock

/-! The inverse smoothness of the actual axis endpoint need not be
assumed separately from the forward endpoint. The manuscript's
source flow is the same real compact-interval axis by uniqueness. -/
namespace ColdStartV13.ClockAxisInverseSmooth
open Set ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainActualForwardClock ColdStartV13.GainSkewScalar
open ColdStartV13.GainSkewRegularity ColdStartV13.GainForwardClock
open ColdStartV13.GainSkewAllOrders
open scoped NNReal ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem actual_axis_inverse_smooth {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (A : E×E→ℝ→E) (hA : ∀ p,A p 0=p.2 ∧ ∀ t∈Icc 0 s,
      HasDerivWithinAt (A p)
        (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 t (A p t))
        (Icc 0 s) t)
    (x : E) (φ : E≃E) (hφ : ∀ w, φ w=A (x,w) s) (hφS : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ φ.symm := by
  let F := scaledPotential U a
  let f := meanForce (gibbs F) F
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hK (q : ℝ) (hq : 0<q) (hqr : q≤r) : LipschitzWith K (f q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  obtain ⟨A',hA',_,_,hΦ⟩ := v13_scalar_skew_is_c1 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
  have hsS : s∈Icc 0 s := right_mem_Icc.mpr hs.le
  obtain ⟨φ',hφ',_,hφ'I,_,_,_⟩ := hΦ s hsS x
  have hAA (p : E×E) : A p s=A' p s := axis_paths_agree A A' f hr hs hs1 K hK hA hA' p s hsS
  have hEqual : φ=φ' := Equiv.ext (fun w=>(hφ w).trans ((hAA (x,w)).trans (hφ' w).symm))
  have hC : ContDiff ℝ 1 φ.symm := by
    rw [hEqual]
    exact hφ'I.of_le (by norm_num)
  rw [contDiff_infty]
  intro n
  exact (equiv_inv_contDiff_succ n φ (hφS.of_le (by simp)) hC).of_le (by simp)

end
end ColdStartV13.ClockAxisInverseSmooth
#print axioms ColdStartV13.ClockAxisInverseSmooth.actual_axis_inverse_smooth
