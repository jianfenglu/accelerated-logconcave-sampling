import ColdStartV13.VisitInitialRawMarkDerivative
import ColdStartV13.VisitGainSpareScalar

/-! Differentiation of the literal original normalized score in the
actual scaled spare direction, with no new phase observable. -/
namespace ColdStartV13.VisitGainTimeNormalizedSpareJet
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitFiniteSparePair (coeff)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitActualNativeMomentumEnergy (rawRead)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d

theorem actual (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hpK : ∀y,0<k y)
    (c ζ : Fin n→ℝ) (hc : ∑i,(c i)^2≤1/128) (hζ : ∀i,0≤ζ i ∧ ζ i≤1)
    {p : ℝ} (hp : 10≤p) (y : State d (n+1)) (v : X) :
    let β := precisionGain p
    let b := observedColumn (spareCompletion (reduced c ζ)) (Fin.last n) β
    let α := coeff c ζ p
    fderiv ℝ (rawZ k p b) y (α • ((0:X),lift (basis (Fin.last n)) v))=
      qJoint k p (rawRead b y) v := by
  intro β b α
  have hβ := (precisionGain_bounds hp).1
  have h := derivative k hk hpK hβ b (Fin.last n) y v
  have hα : α*b (Fin.last n)=β⁻¹ := VisitGainSpareScalar.coefficient c ζ hc hζ hp
  have he : α*(β*b (Fin.last n))=1 := by
    calc
      _ = β*(α*b (Fin.last n)) := by ring
      _ = 1 := by rw [hα,mul_inv_cancel₀ hβ.ne']
  rw [map_smul,h,smul_smul,he,one_smul]

#print axioms actual
end
end ColdStartV13.VisitGainTimeNormalizedSpareJet
