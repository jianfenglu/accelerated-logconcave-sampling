import ColdStartV13.V13LargeConditionFallback
import ColdStartV13.V0107FallbackCore
import ColdStartV13.StandardAxiomAudit

/-! The counted fallback Gaussian path realizes the advertised fallback
law independently of whether the deterministic rounding search succeeds. -/
namespace ColdStartV13.V0107Fallback
open Set Real MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.V0107FallbackCore
open ColdStartV13.V13LargeConditionFallback ColdStartV13.FallbackGaussianTape
open ColdStartV13.V13FallbackTransport ColdStartV13.V13RoundingCertificates
open ColdStartV13.ApproxLMCTransfer
open scoped NNReal RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
local notation "Dim" => Module.finrank ℝ E

/-- The fallback's counted path on its native tape, even when the deterministic
rounding search returns no ellipsoid. -/
theorem fallback_path_preserving {U : E → ℝ} (hD : Differentiable ℝ U)
    (hgU : Measurable (gradient U)) (κ ε : ℝ) :
    let n := (fallbackSetup U κ ε).2.steps
    MeasurePreserving (fun w : Tape E n => (fallbackDrawPath U κ ε (initial n w) (draws n w)).2)
      (tapeLaw n) (fallbackLaw U κ ε) := by
  intro n
  cases hS : (fallbackSetup U κ ε).1.2 with
  | none =>
    simpa only [fallbackDrawPath, fallbackLaw, hS] using (initial_preserving (E:=E) n)
  | some S =>
    let δ := ε/32
    let p := fallbackSetup U κ ε
    let T := roundedMap S (Dim/δ) Dim κ
    let V := fun x => U (T x)+(δ/(fallbackR Dim δ)^2)*‖x‖^2/2
    have hgV : Measurable (gradient V) := by
      have hD' : Differentiable ℝ (U ∘ T) := hD.comp T.differentiable
      have h := regularized_gradient hD' (δ/(fallbackR Dim δ)^2)
      rw [rounded_gradient hD T] at h
      change gradient V = _ at h
      rw [h]
      exact (T.adjoint.continuous.measurable.comp (hgU.comp T.continuous.measurable)).add
        (measurable_id.const_smul _)
    simpa only [fallbackDrawPath, fallbackLaw, hS] using
      (counted_readout_preserving V hgV T p.2.ell p.2.h p.2.cuts n)


end
end ColdStartV13.V0107Fallback

#assert_standard_axioms ColdStartV13.V0107Fallback.fallback_path_preserving
