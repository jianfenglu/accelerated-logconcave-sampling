import ColdStartV13.VisitGainSpareScalar
import ColdStartV13.VisitGainNativeSpare
import ColdStartV13.VisitInitialRawMarkDerivative

/-! With the exact reduced column normalizer, the spare directional
score of the time pair is the same original zβ, without an extra
precision factor (or a change to the old likelihood). -/
namespace ColdStartV13.VisitGainTimeNormalizedSpare
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTranslatedReference
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.VisitSpareTranslation
open ColdStartV13.VisitActualPhaseMomentumL2 (score)
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareRead
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitFiniteSparePair
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitInitialRawMarkDerivative
open scoped RealInnerProductSpace
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "M" => State d (n+1)

theorem actual (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : ArraySpace (n+1) d→L[ℝ]X) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (c ζ : Fin n→ℝ) (hc : ∑i,(c i)^2≤1/128) (hζ : ∀i,0≤ζ i ∧ ζ i≤1)
    {p : ℝ} (hp : 10≤p) (C : M≃M) (hC : ContDiff ℝ 3 C) (hi : ContDiff ℝ 3 C.symm)
    (hD : ∀v,D (atom (Fin.last n) v).2=0)
    (hS : ∀y,peek (Fin.last n) (C y)=peek (Fin.last n) y)
    (hShift : ∀y w,C (y+atom (Fin.last n) w)=C y+atom (Fin.last n) w)
    (y : M) (v : X) :
    let b := observedColumn (spareCompletion (reduced c ζ)) (Fin.last n) (precisionGain p)
    let L := fun x => Real.log (obs C (raw k b) x/ref P r D x)
    dir L (coeff c ζ p • atom (Fin.last n) v) (C y)=inner ℝ (rawZ k p b y) v := by
  intro b L
  have h := VisitGainNativeSpare.score P hr D k hk hkP b C hC hi (Fin.last n) hD hS hShift y v
  change dir L (atom (Fin.last n) v) (C y)=
    b (Fin.last n)*inner ℝ (VisitGainNativeSpare.momentum k b y) v at h
  have hMul (w : M) : dir L (coeff c ζ p • w) (C y)=coeff c ζ p*dir L w (C y) := by
    unfold dir
    rw [map_smul,smul_eq_mul]
  have hz : rawZ k p b y=(precisionGain p)⁻¹ • VisitGainNativeSpare.momentum k b y := by
    unfold rawZ vec score VisitGainNativeSpare.momentum
    rw [map_smul]
    rfl
  rw [hMul,h,hz,real_inner_smul_left,←mul_assoc,
    VisitGainSpareScalar.coefficient c ζ hc hζ hp]

#print axioms actual
end
end ColdStartV13.VisitGainTimeNormalizedSpare
