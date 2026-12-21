import ColdStartV13.VisitImpulseNativeCutoffCurrent
import ColdStartV13.VisitImpulseNativeSignedAlgebra
import ColdStartV13.VisitImpulseLocalRawMoments

namespace ColdStartV13.VisitImpulseNativeSkewL2
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitImpulseFullArrayPair
open ColdStartV13.VisitImpulseNativeSignedAlgebra
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Tape" => ColdStartV13.VisitImpulseFullArrayCurrent.Tape

/-- The signed-cutoff skew field is L² on the original physical tape
using only the original conditional Gaussian KL. In particular the
score used for the correction is the one on this same raw tape. -/
theorem actual (C : Data d) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (x : X) (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H))
    (μ : Measure X) [IsProbabilityMeasure μ] (hKL : klDiv μ (stdGaussian X) ≠ ⊤)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s ∈ Icc (0 : ℝ) (1/16)) (hp : 10 ≤ p) :
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let L := (sourceRetainedJoint μ (axis β e) β).fst
    MemLp (skewPair C hr hr₁ x i l j μ β ζ s) 2 L := by
  intro β e L
  let : IsProbabilityMeasure L := VisitImpulseLocalRawMoments.probability μ β e
  obtain ⟨hb,hb₂,hβ⟩ := physical_gain hp
  have hβhalf : 1/2 ≤ (gain p)^2 := by
    rw [hb₂,le_div_iff₀ (by linarith : 0 < 1+p)]
    linarith
  have he : (∑ k,e k^2) = β^2 := (initial_path C.p1 ζ hs hβhalf).1
  let g : ℝ := s * reduced C.p C.H ζ j
  let Q : Tape C →L[ℝ] X := normalizedRead β e
  let Z : Tape C → X := z μ β ∘ Q
  let B₀ : Tape C → X := g • Z
  have hScore : MemLp Z 2 L := VisitImpulseLocalRawMoments.score_second μ hb hβ e he hKL
  have hScoreC : Continuous Z := (z_C1 μ hβ).continuous.comp Q.continuous
  have hZ : MemLp B₀ 2 L := hScore.const_smul g
  have hZc : Continuous B₀ := hScoreC.const_smul g
  have hRaw : MemLp (id : Tape C → Tape C) 2 L :=
    VisitImpulseLocalRawMoments.array_second μ β e hKL
  exact VisitImpulseNativeCutoffCurrent.corrected_current C hr hr₁ x i l j L hRaw B₀ hZ hZc

end
end ColdStartV13.VisitImpulseNativeSkewL2
#print axioms ColdStartV13.VisitImpulseNativeSkewL2.actual
