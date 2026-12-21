import ColdStartV13.WeightedCompactSobolev
import ColdStartV13.WeightedSobolevCutoff

/-!
# Density of compact C∞ functions for true weighted W¹,²

This is density from the distributional definition, not an assumption
that the requested data lie in the closure of smooth functions.
-/

namespace ColdStartV13.WeightedSobolevDensity

open MeasureTheory Filter Set
open ColdStartV13.WeakSquareRootMollifier ColdStartV13.SobolevConvolutionL2
open ColdStartV13.WeightedCompactSobolev ColdStartV13.WeightedSobolevCutoff
open scoped ENNReal NNReal Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "H" => E →L[ℝ] ℝ

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem eLpNorm_le_of_energy_le {F : Type*} [NormedAddCommGroup F]
    {μ : Measure E} {u : E → F} (hu : AEStronglyMeasurable u μ) {ε : ℝ}
    (hε : 0 ≤ ε) (h : energy μ u ≤ ENNReal.ofReal (ε^2)) :
    eLpNorm u 2 μ ≤ ENNReal.ofReal ε := by
  rw [eLpNorm_two_energy hu]
  calc
    _ ≤ (ENNReal.ofReal (ε^2)) ^ (1/2:ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = _ := by
      rw [ENNReal.ofReal_pow hε,← ENNReal.rpow_natCast (n := 2),← ENNReal.rpow_mul]
      norm_num

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem combine_bounds {F : Type*} [NormedAddCommGroup F]
    {μ : Measure E} {f g h : E → F} (hgh : AEStronglyMeasurable (fun x => g x-h x) μ)
    (hhf : AEStronglyMeasurable (fun x => h x-f x) μ) {ε : ℝ} (hε : 0 ≤ ε)
    (hg : energy μ (fun x => g x-h x) ≤ ENNReal.ofReal ((ε/2)^2))
    (hh : energy μ (fun x => h x-f x) ≤ ENNReal.ofReal ((ε/2)^2)) :
    eLpNorm (fun x => g x-f x) 2 μ ≤ ENNReal.ofReal ε := by
  rw [show (fun x => g x-f x) = (fun x => g x-h x)+(fun x => h x-f x) by
    funext x
    change g x-f x = (g x-h x)+(h x-f x)
    abel]
  refine (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  calc
    _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) :=
      add_le_add (eLpNorm_le_of_energy_le hgh (by positivity) hg)
        (eLpNorm_le_of_energy_le hhf (by positivity) hh)
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- Weighted W¹,² density from the distributional hypotheses with
simultaneous approximation of both components. -/
theorem weak_smooth_approx {w f : E → ℝ} {D : E → H}
    (hw : Continuous w) (hw₀ : ∀ x, 0 < w x) (hD : HasWeakFDeriv f D)
    (hf : MemLp f 2 (weightedHaar w)) (hD2 : MemLp D 2 (weightedHaar w))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ((∀ᵐ x ∂(weightedHaar w), 0 ≤ f x) → (∀ x, 0 ≤ g x)) ∧
      eLpNorm (fun x => g x-f x) 2 (weightedHaar w) ≤ ENNReal.ofReal ε ∧
      eLpNorm (fun x => fderiv ℝ g x-D x) 2 (weightedHaar w) ≤ ENNReal.ofReal ε := by
  let μ := weightedHaar w
  let δ := (ε/2)^2
  have hδ : 0 < δ := by positivity
  obtain ⟨fn,Dn,hN,hf0,hD0⟩ := weak_cutoff_approximation hD hf hD2
  have heF : ∀ᶠ n in atTop, energy μ (fun x => fn n x-f x) < ENNReal.ofReal δ :=
    hf0 (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
  have heD : ∀ᶠ n in atTop, energy μ (fun x => Dn n x-D x) < ENNReal.ofReal δ :=
    hD0 (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
  have he := heF.and heD
  obtain ⟨n,hfn,hDn⟩ := he.exists
  obtain ⟨hW,hfs,hDs,hNf,hND,hfn0⟩ := hN n
  obtain ⟨g,hg,hgs,hg₀,hgF,hgD⟩ :=
    weak_compact_smooth_approx hw hw₀ hW hNf hND hfs hDs hδ
  refine ⟨g,hg,hgs,fun h => hg₀ (hfn0 h),?_,?_⟩
  · exact combine_bounds (hg.continuous.aestronglyMeasurable.sub hNf.aestronglyMeasurable)
      (hNf.aestronglyMeasurable.sub hf.aestronglyMeasurable) hε.le hgF hfn.le
  · exact combine_bounds (((hg.continuous_fderiv (by simp)).aestronglyMeasurable).sub
      hND.aestronglyMeasurable) (hND.aestronglyMeasurable.sub hD2.aestronglyMeasurable)
      hε.le hgD hDn.le

end

end ColdStartV13.WeightedSobolevDensity
