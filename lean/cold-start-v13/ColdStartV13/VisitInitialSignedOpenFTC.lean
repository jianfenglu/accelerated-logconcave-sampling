import ColdStartV13.VisitInitialSignedPairFTC
import ColdStartV13.VisitInitialSignedBound
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue

namespace ColdStartV13.VisitInitialSignedOpenFTC
open Set Filter MeasureTheory
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialSignedPairFTC
open ColdStartV13.VisitInitialSignedBound
open scoped Topology
noncomputable section

/-- Turning the interior native score pairing into its signed clock
integral needs neither differentiability nor any chosen value at the
zero-weight endpoints. Uniform boundedness of its true derivative
gives a Lipschitz extension used only in the FTC. -/
theorem signed_bounded {m : ℕ} (hm : 1≤m) (F g : ℝ→ℝ) (B : NNReal)
    (hD : ∀ t∈Ioo (0:ℝ) (1/2),HasDerivAt F (g t) t)
    (hB : ∀t∈Ioo (0:ℝ) (1/2),‖g t‖₊≤B) :
    signedFejer m F=∫ t in (0:ℝ)..(1/2),(initialCDF m t-t)*g t := by
  have hLip : LipschitzOnWith B F (Ioo (0:ℝ) (1/2)) := by
    apply (convex_Ioo _ _).lipschitzOnWith_of_nnnorm_deriv_le
    · exact fun t ht=>(hD t ht).differentiableAt
    · intro t ht; rw [(hD t ht).deriv]; exact hB t ht
  obtain ⟨G,hG,hEq⟩ := hLip.extend_real
  have hDG (t : ℝ) (ht : t∈Ioo (0:ℝ) (1/2)) : HasDerivAt G (g t) t := by
    apply (hD t ht).congr_of_eventuallyEq
    have hI : ∀ᶠ r in 𝓝 t,r∈Ioo (0:ℝ) (1/2) := isOpen_Ioo.mem_nhds ht
    exact hI.mono (fun r hr=>(hEq hr).symm)
  let ν := (volume : Measure ℝ).restrict (Ioo (0:ℝ) (1/2))
  let : IsFiniteMeasure ν := ⟨by
    dsimp [ν]; rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have hgEq : g=ᵐ[ν] deriv F := (ae_restrict_mem measurableSet_Ioo).mono
    (fun t ht=>(hD t ht).deriv.symm)
  have hgM : AEStronglyMeasurable g ν := (measurable_deriv F).aestronglyMeasurable.congr hgEq.symm
  have hg : IntervalIntegrable g volume (0:ℝ) (1/2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ)≤1/2)]
    exact Integrable.of_bound hgM (B:ℝ) ((ae_restrict_mem measurableSet_Ioo).mono
      (fun t ht=>NNReal.coe_le_coe.mpr (hB t ht)))
  exact (signed_open_congr hm F G hEq).trans (signed_actual hm G g hG.continuous.continuousOn hg hDG)

#print axioms signed_bounded
end
end ColdStartV13.VisitInitialSignedOpenFTC
