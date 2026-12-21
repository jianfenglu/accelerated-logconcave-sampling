import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Every genuine continuous strongly convex potential has a mode
The minimum on the unit ball and one radial strong-convexity inequality
give explicit compact sublevel containment. -/
namespace ColdStartV13.GibbsMode
open Set Filter Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

theorem exists_strongConvexMode {W : E → ℝ} {m : ℝ} (hm : 0 < m)
    (hW : Continuous W) (hconv : StrongConvexOn (univ : Set E) m W) :
    ∃ x₀ : E, ∀ x, W x₀ ≤ W x := by
  obtain ⟨y, hy, hmin⟩ := (isCompact_closedBall (0:E) 1).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hW.continuousOn
  have hY := (isMinOn_iff.mp hmin) 0 (Metric.mem_closedBall_self zero_le_one)
  let R := 1+2*(W 0-W y)/m
  have hR : 1 ≤ R := le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hY)) hm.le)
  obtain ⟨x₀,hx,hmin₀⟩ := (isCompact_closedBall (0:E) R).exists_isMinOn
    ⟨0,Metric.mem_closedBall_self (zero_le_one.trans hR)⟩ hW.continuousOn
  refine ⟨x₀,fun x => ?_⟩
  by_cases h : x ∈ Metric.closedBall (0:E) R
  · exact isMinOn_iff.mp hmin₀ x h
  · have hh : R < ‖x‖ := lt_of_not_ge fun hxR => h (by simpa using hxR)
    have hz := (zero_lt_one.trans_le hR).trans hh
    let t := ‖x‖⁻¹
    have ht : 0 ≤ t := inv_nonneg.mpr hz.le
    have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (hR.trans hh.le)
    have hnorm : ‖t • x‖ = 1 := by
      dsimp [t]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hz.le),inv_mul_cancel₀ hz.ne']
    have htest := isMinOn_iff.mp hmin (t • x) (by simp [hnorm])
    have hmix := hconv.2 (mem_univ x) (mem_univ (0:E)) ht (sub_nonneg.mpr ht1)
      (show t+(1-t)=1 by ring)
    rw [smul_eq_mul,smul_eq_mul,smul_zero,add_zero,sub_zero] at hmix
    have hcalc : t*(1-t)*(m/2*‖x‖^2) = m/2*(‖x‖-1) := by
      dsimp [t]
      field_simp
    have hlarge : W 0-W y < m/2*(‖x‖-1) := by
      have h1 : 2*(W 0-W y)/m < ‖x‖-1 := by dsimp [R] at hh; linarith only [hh]
      have h2 := (div_lt_iff₀ hm).mp h1
      linarith only [h2]
    have hpos : W 0 ≤ W x := by
      by_contra! hn
      have hbad : t*W x ≤ t*W 0 := mul_le_mul_of_nonneg_left hn.le ht
      rw [hcalc] at hmix
      linarith only [hbad,hmix,htest,hlarge,show t*W 0+(1-t)*W 0=W 0 by ring]
    exact (isMinOn_iff.mp hmin₀ 0 (Metric.mem_closedBall_self (zero_le_one.trans hR))).trans hpos

end
end ColdStartV13.GibbsMode
