import ColdStartV13.V0808MixedT4PhysicalLower
import ColdStartV13.VisitSelectedSpectralTransport
import ColdStartV13.VisitPhysicalMomentumLower

/-! After the actual per-p block equality has been put on the same
measured retained-by-precision tape, no all-p conull selection is
necessary to identify the original multiplier. -/
namespace ColdStartV13.V0808MixedT4SelectedBind
open Set Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitPositionClockMarker (momentumBlock retainedBlock selectedBlock lowerMomentum)
open ColdStartV13.VisitGaussianFibreClock (fibreQ)
open ColdStartV13.VisitMomentumRegression (absoluteGain physicalMomentumPotential)
open ColdStartV13.VisitMomentumForm (qCoordinates)
open ColdStartV13.VisitMatrixCoordinates (toOperator)
open ColdStartV13.VisitDerivativeBump (bumpLaw)
open ColdStartV13.VisitPhysicalMomentumMatrix
  (fibreQ_is_actual physicalStd physicalClockT physicalClockMatrixKernel physicalMatrixObserver)
open ColdStartV13.VisitPhysicalMomentumLower (physicalClockOperator)
open ColdStartV13.VisitSelectedSpectralTransport (bump_prod_operator_integral)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedT4PhysicalLower (K retained loLog)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "Op" => X→L[ℝ]X

theorem averaged_point (D : Inputs d) {E : D.Ambient≃D.Ambient} {a v : ℝ}
    (rv : D.Factor E v) (c₀ : 0≤D.retainedMass) (c₁ : D.retainedMass≤1/128)
    (ha : 10≤a) (χ : ℝ→ℝ) (hχ : Measurable χ) (hχ₀ : ∀p,0≤χ p)
    (w : ℝ→S→X) (r : X×D.Erased) (o : X)
    (hSection : ∀ᵐ p ∂volume.restrict (Icc a (a+1)),∀ u,
      momentumBlock (w p) (r.1,u) =
        toOperator (qCoordinates (physicalMomentumPotential ((K D rv) r) D.retainedMass p) u)) :
    selectedBlock w D.retainedMass a v χ o r.1 =
      physicalClockOperator ((K D rv) r) χ D.retainedMass a (a+1) v o := by
  let ρ := (volume : Measure ℝ).restrict (Icc a (a+1))
  let ν := bumpLaw a χ
  let γ := stdGaussian X
  let κ := K D rv
  let c := D.retainedMass
  let G := fun q : ℝ×X=>qCoordinates (physicalMomentumPotential (κ r) c q.1)
    (lowerMomentum c v q.1 o q.2)
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  have hAc : ν≪ρ :=
    withDensity_absolutelyContinuous ρ (fun p=>ENNReal.ofReal (χ p))
  have hSν : ∀ᵐ p ∂ν,∀ u,
      momentumBlock (w p) (r.1,u) =
        toOperator (qCoordinates (physicalMomentumPotential (κ r) c p) u) :=
    hAc.ae_le hSection
  have hS : ∀ᵐ q : ℝ×X ∂ν.prod γ,∀ u,
        momentumBlock (w q.1) (r.1,u) =
          toOperator (qCoordinates (physicalMomentumPotential (κ r) c q.1) u) :=
    (Measure.quasiMeasurePreserving_fst (μ:=ν) (ν:=γ)).ae hSν
  have hEq : selectedBlock w c a v χ o r.1=∫ q,toOperator (G q) ∂ν.prod γ := by
    unfold selectedBlock
    apply integral_congr_ae
    filter_upwards [hS] with q hq
    exact hq _
  rw [hEq,bump_prod_operator_integral a χ hχ hχ₀ G]
  change toOperator (∫ q : ℝ×X,χ q.1 • G q ∂ρ.prod γ)=
    toOperator (physicalClockT (κ r) χ c a (a+1) v o)
  congr 1
  unfold physicalClockT
  apply integral_congr_ae
  have hI : ∀ᵐ q : ℝ×X ∂ρ.prod γ,q.1∈Icc a (a+1) :=
    (Measure.quasiMeasurePreserving_fst (μ:=ρ) (ν:=γ)).ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hI] with q hq
  change χ q.1 • G q =
    χ q.1 • fibreQ (κ r) (absoluteGain c) (physicalStd c)
      (q.1,lowerMomentum c v q.1 o q.2)
  rw [fibreQ_is_actual (κ r) c₀ c₁ (ha.trans hq.1)]

end
end ColdStartV13.V0808MixedT4SelectedBind
#assert_standard_axioms ColdStartV13.V0808MixedT4SelectedBind.averaged_point
