import ColdStartV13.VisitImpulseNativePhaseDraw
import ColdStartV13.ComparisonMomentStep
import ColdStartV13.VisitImpulseLocalRawFieldBaseL2

namespace ColdStartV13.VisitImpulseNativePhaseMoment
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitImpulseNativePhaseSource
open ColdStartV13.VisitImpulseNativePhaseDraw ColdStartV13.ComparisonMomentStep
open ColdStartV13.ExponentialSquareMoment ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitImpulseLocalSkewTest
open ColdStartV13.VisitCoefficientSplitArray
open scoped NNReal
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "G" => (((X × X) × X) × A)

private def drawLinear (β : ℝ) (e : Fin m → ℝ) : G →L[ℝ] (X × A) :=
  let old : G →L[ℝ] ((X × X) × X) := ContinuousLinearMap.fst ℝ _ _
  let pair₀ := (ContinuousLinearMap.fst ℝ (X × X) X).comp old
  let p := (ContinuousLinearMap.fst ℝ X X).comp pair₀
  let v := (ContinuousLinearMap.snd ℝ X X).comp pair₀
  let g := (ContinuousLinearMap.snd ℝ (X × X) X).comp old
  let a : G →L[ℝ] A := ContinuousLinearMap.snd ℝ _ _
  let J := axis (d:=d) β e
  p.prod (a + J.comp (β • v + Real.sqrt (1-β^2) • g - J.adjoint.comp a))

/-- The phase measure actually used in the signed cutoff inherits
the original phase moment. This uses the exact joint affine sampler,
not a bound on every conditional position law. -/
theorem actual (Λ : Measure (X × X)) [IsProbabilityMeasure Λ] (hΛ : HasMoment Λ)
    (β : ℝ) (e : Fin m → ℝ) : HasMoment (phase Λ β e) := by
  let D : G →L[ℝ] (X × A) := drawLinear β e
  have hD : (D : G → X × A) = draw β e := rfl
  have hM : HasMoment ((Λ.prod (stdGaussian X)).prod (stdGaussian A)) :=
    prod_hasMoment (prod_hasMoment hΛ (std_hasMoment (E:=X))) (std_hasMoment (E:=A))
  rw [VisitImpulseNativePhaseDraw.law, ← hD]
  exact map_lipschitz D.lipschitzWith hM

private theorem memLp_id_of_moment {Y : Type*} [NormedAddCommGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {ρ : Measure Y} (hρ : HasMoment ρ) :
    MemLp (id : Y → Y) 2 ρ := by
  obtain ⟨a,ha,hInt⟩ := hρ
  apply (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).2
  refine (hInt.const_mul a⁻¹).mono' (continuous_norm.pow 2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  change ‖‖y‖^2‖ ≤ a⁻¹ * Real.exp (a*‖y‖^2)
  rw [Real.norm_of_nonneg (sq_nonneg ‖y‖)]
  calc
    ‖y‖^2 = a⁻¹*(a*‖y‖^2) := by rw [←mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    _ ≤ a⁻¹*Real.exp (a*‖y‖^2) := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (inv_nonneg.mpr ha.le)

/-- Both physical W/G ports and the true earlier centre, including
the random old position, are jointly L² on this phase law. -/
theorem read_second (C : Data d) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (hΛ : HasMoment Λ) (β : ℝ) (e : Fin (Total C.p C.H + 1) → ℝ)
    (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H)) :
    MemLp (fun z : X × Tape C =>
      (center C.frame z.1 i l z.2, VisitImpulseFullArrayPair.pair j z.2)) 2 (phase Λ β e) := by
  let T := Tape C
  let p : X × T →L[ℝ] X := ContinuousLinearMap.fst ℝ _ _
  let a : X × T →L[ℝ] T := ContinuousLinearMap.snd ℝ _ _
  let W := reads C.p C.H d
  let hKeep := (keep (m:=Total C.p C.H) (d:=d)).lipschitzWith.comp a.lipschitzWith
  let R : X × T → X × (X × X) := fun z => (center C.frame z.1 i l z.2, VisitImpulseFullArrayPair.pair j z.2)
  obtain ⟨_,hC⟩ := C.frame.physicalCenter_lipschitz p.lipschitzWith
    (W.Z.lipschitzWith.comp hKeep) (fun k => ⟨_,(W.W k).lipschitzWith.comp hKeep⟩)
    (fun k => ⟨_,(W.G k).lipschitzWith.comp hKeep⟩) i l
  let B₀ : T →L[ℝ] (X × X) := pairLin j
  have hR : ∃ K : NNReal, LipschitzWith K R := ⟨_,hC.prodMk (B₀.lipschitzWith.comp a.lipschitzWith)⟩
  obtain ⟨_,hR⟩ := hR
  have hRM : HasMoment ((phase Λ β e).map R) := map_lipschitz hR (actual Λ hΛ β e)
  exact (memLp_id_of_moment hRM).comp_of_map hR.continuous.aemeasurable

end
end ColdStartV13.VisitImpulseNativePhaseMoment
#print axioms ColdStartV13.VisitImpulseNativePhaseMoment.actual
#print axioms ColdStartV13.VisitImpulseNativePhaseMoment.read_second
