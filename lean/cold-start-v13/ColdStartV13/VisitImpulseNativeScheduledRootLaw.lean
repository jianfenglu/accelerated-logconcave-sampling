import ColdStartV13.VisitImpulseNativeRootReadLaw
import ColdStartV13.VisitImpulseNativeStaticSignedPhase

namespace ColdStartV13.VisitImpulseNativeScheduledRootLaw
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitImpulseNativePhaseSource ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitOuterArithmetic ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitImpulseCompactObservedRaw ColdStartV13.VisitImpulseCompactPhysicalCoeff ColdStartV13.VisitSparePhysical
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

private theorem read_cast {m n : ℕ} (e : m+1=n+1) :
    (VisitImpulseNativeRootReadLaw.read (d:=d) (0:Fin (n+1))) ∘
      (Prod.map id (castArray e))=
      VisitImpulseNativeRootReadLaw.read (0:Fin (m+1)) := by
  have h : m=n := Nat.succ.inj e
  subst n
  rfl

/-- The exact original root marginal expressed in the scheduled clock
array type, without reindexing its physical X or its original Z. -/
theorem actual (C : Data d) (hh : h+1=C.H) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep time : ℕ) (g₁ g₂ w : ℝ) (hw : 10≤w) :
    let nw := Wn C.p h
    let n := (paddedRows C.p (h+1) nw g₁ g₂).length
    let ζ : Fin n→ℝ := fun _=>1
    let Λ := phaseLaw C.frame h ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (jstep+1)).1
    let μ := rawLaw C.frame h ξ history jstep (h+1) nw time g₁ g₂ (paths C.p h) ζ w
    let β := precisionGain w
    let s := sampleLength (1/16) g₁ g₂
    let v := full β (retained C.p C.H (fun _=>⟨1,by norm_num⟩) s)
    μ.map (VisitImpulseNativeRootReadLaw.read (d:=d) 0)=
      (phase Λ β v).map (VisitImpulseNativeRootReadLaw.read (d:=d) 0) := by
  intro nw n ζ Λ μ β s v
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (jstep+1)).1
  let v₀ := full β (retained C.p (h+1) (ones (p:=C.p) (h:=h)) s)
  let e : Total C.p C.H+1=Total C.p (h+1)+1 := congrArg (fun k=>Total C.p k+1) hh.symm
  let T : X×ArraySpace (Total C.p C.H+1) d→X×ArraySpace (Total C.p (h+1)+1) d :=
    Prod.map id (castArray e)
  have hT : Measurable T := by
    have hC {m n : ℕ} (ee : m=n) : Measurable (castArray (d:=d) ee) := by
      subst n
      exact measurable_id
    exact measurable_id.prodMap (hC e)
  let r : X×ArraySpace (Total C.p (h+1)+1) d→X×X := VisitImpulseNativeRootReadLaw.read 0
  have hr : Measurable r := VisitImpulseNativeRootReadLaw.read_meas 0
  have hc : (phase Λ β v).map T=phase Λ β v₀ :=
    VisitImpulseNativeStaticSignedPhase.phase_cast (p:=C.p) Λ hh β s
  have hμ : μ.map (VisitImpulseNativeRootReadLaw.read (d:=d) 0)=(phase Λ β v₀).map r :=
    VisitImpulseNativeRootReadLaw.actual (h:=h) C.frame C.p1 ξ history jstep time g₁ g₂ w hw
  rw [hμ,←hc,Measure.map_map hr hT]
  exact congrArg (fun u=>(phase Λ β v).map u) (read_cast e)

end
end ColdStartV13.VisitImpulseNativeScheduledRootLaw
#print axioms ColdStartV13.VisitImpulseNativeScheduledRootLaw.actual
