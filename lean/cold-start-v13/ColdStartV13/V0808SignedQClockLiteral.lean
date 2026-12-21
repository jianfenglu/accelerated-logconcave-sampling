import ColdStartV13.V0808SignedQRootOnlyClock
import ColdStartV13.V0808ScheduledLiteralRate
import ColdStartV13.VisitEdropSharedFejerClock
import ColdStartV13.V0808FejerBracketSwap

/-! Dock the exact physical signed root to the canonical original literal
clock derivative. The bracket and length integrations are separate; this
fixed comparison uses no rate-integrability premise. -/
namespace ColdStartV13.V0808SignedQClockLiteral
open Set MeasureTheory ProbabilityTheory
open VisitArrayConditioning VisitEdropInitialSignedSetup
open VisitInitialEntropySignedWitnessCompare VisitActualMovingChartControls
open V0808OldBracketL1 (likelihood)
open V0808InitialRootReadLaw (onlyRoot)
open VisitTerminalAllLabels (paths)
noncomputable section
variable {d h : ℕ}

theorem actual (q : Setup d h) (hξ : 0 < q.ξ) (hw : 10 ≤ q.w)
    (e : ℝ → q.M ≃ q.M) (he : ∀ t ∈ IntTime, ∀ y, e t y = q.chart (t,y)) :
    let R := V0808ScheduledLiteralRate.literal q.C q.depth q.ξ q.history q.jstep (h+1)
      q.nw q.time q.g₁ q.g₂ (paths q.C.p h) onlyRoot e
    VisitEdropInitialCompactSigned.value (h:=h) q.C.frame q.phase (q.length,q.w) =
      q.length * (∫ t in (0:ℝ)..(1/2), V0808FejerBracketSwap.weight q.C.p t * R (t,q.w)) := by
  intro R
  let k := likelihood q.C q.depth q.ξ q.history q.jstep q.w
  obtain ⟨hk,hkp,hK⟩ :=
    (V0808CanonicalOldLikelihood.actual q.C.frame q.depth hξ q.history q.jstep).2 q.w hw
  have hK' : q.good k := hK
  have hk' : ContDiff ℝ 2 k := hk
  have hkp' : ∀ z, 0 < k z := hkp
  have hClock :
      V0808SignedQRootOnlyClock.signed q k e =
        q.length * (∫ t in (0:ℝ)..(1/2),
          (VisitInitialSignedPairFTC.initialCDF q.C.p t - t) * R (t,q.w)) := rfl
  have hWeight :
      (fun t : ℝ => VisitInitialSignedPairFTC.initialCDF q.C.p t - t) =
        V0808FejerBracketSwap.weight q.C.p := by
    funext t
    exact VisitEdropSharedFejerClock.coefficient q.C.p1 t
  calc
    _ = V0808SignedQRootOnlyClock.signed q k e :=
      (V0808SignedQRootOnlyClock.actual q hξ hw k hk' hkp' hK' e he).symm
    _ = q.length * (∫ t in (0:ℝ)..(1/2),
          (VisitInitialSignedPairFTC.initialCDF q.C.p t - t) * R (t,q.w)) := hClock
    _ = _ := congrArg (fun W : ℝ → ℝ =>
      q.length * (∫ t in (0:ℝ)..(1/2), W t * R (t,q.w))) hWeight

end
end ColdStartV13.V0808SignedQClockLiteral
#assert_standard_axioms ColdStartV13.V0808SignedQClockLiteral.actual
#print axioms ColdStartV13.V0808SignedQClockLiteral.actual
