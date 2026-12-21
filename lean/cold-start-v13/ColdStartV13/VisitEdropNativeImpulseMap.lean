import ColdStartV13.VisitEdropNativeLawInput
import ColdStartV13.VisitEdropActualPreNoiseMeasurable
import ColdStartV13.VisitImpulseNativeExactClockInput

namespace ColdStartV13.VisitEdropNativeImpulseMap
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitEdropActualNoiseColumn
open ColdStartV13.VisitEdropActualPreNoisePoint ColdStartV13.ComparisonTableTree
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "E" => State d (M p h)

def chartMap (F : Frame p q L X) (g₁ g₂ : ℝ) : E→E :=
  let J := lift (d:=d) (basis (slot (p:=p) (h:=h) none))
  VisitImpulseNativeExactHead.formula F J ∘ VisitImpulseNativeExactLocal.formula F g₁ g₂

def projection (g₁ g₂ : ℝ) (z : E) : X×X :=
  let s := sampleLength (1/16) g₁ g₂
  let J := lift (d:=d) (basis (slot (p:=p) (h:=h) none))
  let Q := lift (d:=d) (nativeAxis p h g₁ g₂)
  (z.1+(s/2) • Q.adjoint z.2-(1/2:ℝ) • J.adjoint z.2,Q.adjoint z.2)

theorem projection_measurable (g₁ g₂ : ℝ) : Measurable (projection g₁ g₂ : E→X×X) := by
  let s := sampleLength (1/16) g₁ g₂
  let J := lift (d:=d) (basis (slot (p:=p) (h:=h) none))
  let Q := lift (d:=d) (nativeAxis p h g₁ g₂)
  let y : E→X := Prod.fst
  let u : E→X := fun z=>Q.adjoint z.2
  let v : E→X := fun z=>J.adjoint z.2
  have hy : Measurable y := measurable_fst
  have hu : Measurable u := Q.adjoint.continuous.measurable.comp measurable_snd
  have hv : Measurable v := J.adjoint.continuous.measurable.comp measurable_snd
  unfold projection
  exact ((hy.add (hu.const_smul (s/2))).sub (hv.const_smul (1/2:ℝ))).prodMk hu

/-- The literal existing entropy law, expressed as its two native maps. -/
theorem formula (C : Data d) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep time : ℕ) (g₁ g₂ : ℝ) :
    VisitImpulseNativeExactClockTerms.impulseLaw C h ξ history jstep time g₁ g₂ =
      ((VisitEdropNativeLawInput.source (h:=h) C.frame ξ history jstep time g₁ g₂).map
        (chartMap C.frame g₁ g₂)).map (projection g₁ g₂) := by
  unfold VisitImpulseNativeExactClockTerms.impulseLaw VisitEdropNativeLawInput.source
    chartMap projection
  dsimp only
  rw [same_axis (p:=C.p) (h:=h) g₁ g₂]
  rw [show (1/2:ℝ)*sampleLength (1/16) g₁ g₂=sampleLength (1/16) g₁ g₂/2 by ring]

/-- Flatten the same actual physical entropy map using the true chart. -/
theorem actual (C : Data d) (hh : h≤C.k) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep time : ℕ) (g₁ g₂ : ℝ) :
    VisitImpulseNativeExactClockTerms.impulseLaw C h ξ history jstep time g₁ g₂ =
      (VisitEdropNativeLawInput.source (h:=h) C.frame ξ history jstep time g₁ g₂).map
        (nativeRead C.frame g₁ g₂) := by
  let μ := VisitEdropNativeLawInput.source (h:=h) C.frame ξ history jstep time g₁ g₂
  let : IsProbabilityMeasure μ :=
    VisitEdropNativeLawInput.probability (h:=h) C.frame ξ history jstep time g₁ g₂
  have hμ := VisitEdropNativeLawInput.moment (h:=h) C.frame ξ history jstep time g₁ g₂
  have hΦ : Measurable (chartMap (h:=h) C.frame g₁ g₂) :=
    VisitEdropActualPreNoiseMeasurable.chart C hh g₁ g₂ μ hμ
  exact (formula (h:=h) C ξ history jstep time g₁ g₂).trans
    (Measure.map_map (projection_measurable g₁ g₂) hΦ)

end
end ColdStartV13.VisitEdropNativeImpulseMap
#print axioms ColdStartV13.VisitEdropNativeImpulseMap.formula
#print axioms ColdStartV13.VisitEdropNativeImpulseMap.actual
