import ColdStartV13.VisitNativeAncestralDensity
import ColdStartV13.VisitComplementCoordinates
import ColdStartV13.VisitComplementDensity
import ColdStartV13.VisitGaussianArrayLikelihood
import ColdStartV13.VisitMovingGainScore
import ColdStartV13.VisitAmbientGainPDE
import ColdStartV13.VisitRawLogPrice

namespace ColdStartV13.VisitInitialRawLikelihoodUnique
open MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitGaussianArrayLikelihood ColdStartV13.VisitMovingGainScore
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitRawLogPrice ColdStartV13.RelativeDeBruijn
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "E" => State d n

/-- The same fixed Gaussian-normalized native Haar law has only one
positive continuous retained likelihood once its actual normalized
read b is an isometry. This identifies the finite-p source score
chosen by two independent certified initial-clock derivations. -/
theorem actual (b : Fin n→ℝ) (hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X)
    (k₁ k₂ : Joint X→ℝ) (h₁ : ContDiff ℝ 2 k₁) (h₂ : ContDiff ℝ 2 k₂)
    (hp₁ : ∀y,0<k₁ y) (hp₂ : ∀y,0<k₂ y)
    (hLaw : densityLaw (vol d n) (raw k₁ b)=densityLaw (vol d n) (raw k₂ b)) :
    k₁=k₂ := by
  let m := vol d n
  let : m.IsAddHaarMeasure := by dsimp [m,vol];infer_instance
  have hj₁ := raw_jets k₁ h₁ hp₁ b
  have hj₂ := raw_jets k₂ h₂ hp₂ b
  have h := density_unique m (raw k₁ b) (raw k₂ b)
    hj₁.1.continuous hj₂.1.continuous (fun y=>(hj₁.2 y).le) (fun y=>(hj₂.2 y).le) hLaw
  funext w
  let x := (WithLp.ofLp w).1
  let z := (WithLp.ofLp w).2
  let y : E := (x,lift b z)
  have hz : (lift b).adjoint (lift b z)=z := DFunLike.congr_fun hb z
  have hw : readL b y=w := by
    change WithLp.toLp 2 (x,(lift b).adjoint (lift b z))=w
    exact congrArg (fun a : X=>WithLp.toLp 2 (x,a)) hz
  have hh := congrFun h y
  change pairDensity stdDensity y*k₁ (readL b y)=pairDensity stdDensity y*k₂ (readL b y) at hh
  rw [hw] at hh
  exact mul_left_cancel₀ (mul_pos (stdDensity_pos y.1) (stdDensity_pos y.2)).ne' hh

#print axioms actual
end
end ColdStartV13.VisitInitialRawLikelihoodUnique
