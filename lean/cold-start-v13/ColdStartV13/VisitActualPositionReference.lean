import ColdStartV13.VisitArrayConditioning
import ColdStartV13.VisitGaussianSupply
import ColdStartV13.HeatNoiseScore

namespace ColdStartV13.VisitActualPositionReference
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.HeatNoiseScore
open scoped NNReal
noncomputable section

variable {d : ℕ}
local notation "D" => Space d
local notation "G" => stdGaussian D
local notation "L" => (D×D)×(Realization d×D)
local notation "U" => L×D

/-- Exact input `hsi` for the two-precision source theorem. Only the
first latent position moment and a Lipschitz reference score are used;
the other parts of the chronological tape do not affect this argument. -/
theorem actual_mixed_reference_integrable
    (ρ : Measure (D×D)) [IsProbabilityMeasure ρ] (v : ℝ)
    (hX₀ : Integrable (Prod.snd : D×D → D) ρ)
    {s : D→D} {c : ℝ≥0} (hs : LipschitzWith c s) :
    Integrable (fun z : U => s (heatObservation v (z.1.1.2,z.2)))
      ((ρ.prod ((baseMeasure d).prod G)).prod G) := by
  let ν₀ : Measure L := ρ.prod ((baseMeasure d).prod G)
  let μ : Measure U := ν₀.prod G
  let X := fun z : U => heatObservation v (z.1.1.2,z.2)
  have hG : Integrable (id : D→D) G := IsGaussian.integrable_id
  have hL : Integrable (fun z : L => z.1.2) ν₀ :=
    hX₀.comp_fst ((baseMeasure d).prod G)
  have hXi : Integrable X μ := (hL.comp_fst G).add ((hG.comp_snd ν₀).smul (Real.sqrt v))
  have hXc : Continuous (heatObservation (E:=D) v) := by unfold heatObservation; fun_prop
  have hX : Measurable X := hXc.measurable.comp
    ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  have hSM : AEStronglyMeasurable (fun z => s (X z)) μ :=
    (hs.continuous.stronglyMeasurable.comp_measurable hX).aestronglyMeasurable
  refine ((hXi.norm.const_mul (c:ℝ)).add (integrable_const ‖s 0‖)).mono' hSM (.of_forall fun z => ?_)
  calc
    ‖s (X z)‖ = ‖(s (X z)-s 0)+s 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖s (X z)-s 0‖+‖s 0‖ := norm_add_le _ _
    _ ≤ (c:ℝ)*‖X z‖+‖s 0‖ :=
      add_le_add_left (by simpa only [dist_eq_norm,sub_zero] using hs.dist_le_mul (X z) 0) _

end
end ColdStartV13.VisitActualPositionReference
