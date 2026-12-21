import ColdStartV13.ConditionDispatch
import ColdStartV13.FallbackGaussianTape

/-!
# The large branch's independent draw tape realizes the dispatched law

This identification uses no moderate-branch theorem: it follows the
same successful rounding result and the exact counted scalar path.
-/

namespace ColdStartV13.ConditionDispatchTape

open Real Set MeasureTheory InnerProductSpace
open ColdStartV13.Precision ColdStartV13.VisitController ColdStartV13.VisitArithmetic
open ColdStartV13.VisitScheduledDriver ColdStartV13.FallbackDenseUpdate ColdStartV13.FallbackDenseSearch
open ColdStartV13.FallbackChargedSearch ColdStartV13.RoundingCapExecution ColdStartV13.V13RoundingCertificates
open ColdStartV13.V13LargeConditionFallback ColdStartV13.V13FallbackScalarTape ColdStartV13.FallbackGaussianTape
open ColdStartV13.FallbackScheduleExecution ColdStartV13.ApproxLMCTransfer ColdStartV13.FallbackQueryAccounting
open ColdStartV13.ConditionSplitAbsorption ColdStartV13.ConditionDispatch
open ColdStartV13.V13FallbackTransport
open scoped RealInnerProductSpace NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

local notation "Dim" => Module.finrank ℝ E

omit [MeasurableSpace E] [BorelSpace E] in
/-- The output value, not just its pathwise count, follows the actual
large branch on its finite standard Gaussian draw tape. -/
theorem dispatch_path_big {U : E → ℝ} (hD : Differentiable ℝ U) (A : ℕ) {κ ε : ℝ}
    (hbig : size Dim ε^thresholdPower < κ) (md : Supply Dim) (x : E) (l : List E) :
    fromCoords (((run A ε κ (coordinateOracle (gradient U)) md (coords x) (l.map coords)).value).sample) =
      (fallbackDrawPath U κ ε x l).2 := by
  simp only [run,Exec.thenDo,dispatchRun_exact,decide_eq_true hbig,ite_true,Exec.pure,fallbackRun_realized hD,
    fromCoords_coords]

theorem dispatch_big_tape_law {U : E → ℝ} (hD : Differentiable ℝ U) (A : ℕ) {κ : ℝ≥0} (hκ : 1 ≤ κ)
    (hU : StrongConvexOn univ (κ:ℝ)⁻¹ U) (hG : LipschitzWith 1 (gradient U))
    (h0 : U 0 = 0) (hn : ∀ x, 0 ≤ U x) (hd : 1 ≤ Dim)
    {ε : ℝ} (hε : 0 < ε) (hbig : size Dim ε^thresholdPower < κ) (md : Supply Dim) :
    let N := (fallbackSetup U κ ε).2.steps
    (tapeLaw N).map (fun w : Tape E N =>
      fromCoords (((run A ε κ (coordinateOracle (gradient U)) md (coords (initial N w))
        ((draws N w).map coords)).value).sample)) = dispatchLaw U A ε κ := by
  intro N
  let δ := ε/32
  let p := fallbackSetup U κ ε
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨_,S,hSout,_,_,_,_,_⟩ := v13_gradient_rounding_execution hD hκ hU hG h0 hn hd hδ
  have hS : p.1.2 = some S := hSout
  let T := roundedMap S (Dim/δ) Dim κ
  let V := fun x => U (T x)+(δ/(fallbackR Dim δ)^2)*‖x‖^2/2
  let g := proximalSearchDrift V p.2.ell p.2.cuts
  have hg₀ : Measurable (gradient U) := hG.continuous.measurable
  have hgV : Measurable (gradient V) := by
    have hD' : Differentiable ℝ (U ∘ T) := hD.comp T.differentiable
    have h := regularized_gradient hD' (δ/(fallbackR Dim δ)^2)
    rw [rounded_gradient hD T] at h
    change gradient V = _ at h
    rw [h]
    exact (T.adjoint.continuous.measurable.comp (hg₀.comp T.continuous.measurable)).add
      (measurable_id.const_smul _)
  have hg : Measurable g := proximalSearchDrift_measurable hgV _ _
  have hdraw : (fun w : Tape E N =>
      fromCoords (((run A ε κ (coordinateOracle (gradient U)) md (coords (initial N w))
        ((draws N w).map coords)).value).sample)) = T ∘ endpoint g p.2.h N := by
    funext w
    rw [dispatch_path_big hD A hbig]
    unfold fallbackDrawPath
    change (match p.1.2 with
      | none => (p.1.1,initial N w)
      | some S' =>
        let T' := roundedMap S' (Dim/δ) Dim κ
        let V' := fun x => U (T' x)+(δ/(fallbackR Dim δ)^2)*‖x‖^2/2
        let v := countedLMCPath V' p.2.ell p.2.h p.2.cuts (initial N w) (draws N w)
        (p.1.1+v.1,T' v.2)).2 = _
    rw [hS]
    change T (countedLMCPath V p.2.ell p.2.h p.2.cuts (initial N w) (draws N w)).2 = _
    rw [counted_path_endpoint]
    rfl
  rw [hdraw,← Measure.map_map T.continuous.measurable (endpoint_measurable g hg p.2.h N),
    endpoint_law _ hg,dispatchLaw,ite_eq_left hbig]
  unfold fallbackLaw
  change _ = (match p.1.2 with
    | none => ProbabilityTheory.stdGaussian E
    | some S' =>
      let T' := roundedMap S' (Dim/δ) Dim κ
      let V' := fun x => U (T' x)+(δ/(fallbackR Dim δ)^2)*‖x‖^2/2
      (lmcLaw (proximalSearchDrift V' p.2.ell p.2.cuts) p.2.h p.2.steps).map T')
  rw [hS]

end
end ColdStartV13.ConditionDispatchTape
