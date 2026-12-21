import ColdStartV13.VisitAdjointSourcePricedPair
import ColdStartV13.VisitPositionClockMarker
import ColdStartV13.VisitPositionAugmentedHessian
import ColdStartV13.VisitRectangularPositionAdjoint

namespace ColdStartV13.VisitActualPricedPositionPair
open MeasureTheory Finset Real InnerProductSpace ContinuousLinearMap ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionAugmentedHessian (hNRoot)
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv jetCost scoreCost)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitAdjointSourcePricedPair (priced_adjoint_pair)
open scoped ContDiff Gradient RealInnerProductSpace
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Y" => V K

omit [DecidableEq I] in
theorem actual_priced_position_pair (μ : Measure S) (f : S → Y) (hF : MemLp f 2 μ)
    (W : X → ℝ) (hW : ContDiff ℝ 2 W) (N : X → Y →L[ℝ] X) (ℓ : X → X → ℝ)
    (w : ℝ → S → X) (c a v : ℝ) (χ : ℝ → ℝ) (Ew Eu Q : ℝ) :
    let e := std (I:=I)
    let T := fun o => selectedBlock w c a v χ o
    let M := hNRoot W hW N
    let H := fun z : S => hsSq e ((M z.1).comp (T z.2 z.1)) + localClockJet w c a v χ z.1 z.2
    let U := fun z : S => scoreCost (gradient (ℓ z.2)) (T z.2) z.1
    let Δ := fun z : S => localDiv e (gradient W) (sourceR N (T z.2)) z.1
    AEStronglyMeasurable Δ μ → Integrable (fun z => ‖Δ z‖^2) μ →
    Integrable H μ → Integrable U μ →
    (∫ z, ‖Δ z‖^2 ∂μ) ≤ 100*(∫ z, H z + U z ∂μ) →
    (∫ z, H z ∂μ) ≤ (4*v^2)*(Ew+4*v^2*Eu) →
    (∫ z, U z ∂μ) ≤ Q →
    Integrable (fun z => ⟪f z,Δ z⟫) μ ∧
    |∫ z, ⟪f z,Δ z⟫ ∂μ| ≤
      √(∫ z, ‖f z‖^2 ∂μ)*√(100*((4*v^2)*(Ew+4*v^2*Eu)+Q)) := by
  intro e T M H U Δ hm hi hh hu hΔ hP hQ
  exact priced_adjoint_pair μ f Δ H U hF hm hi hh hu hΔ _ Q hP hQ

end
end ColdStartV13.VisitActualPricedPositionPair

