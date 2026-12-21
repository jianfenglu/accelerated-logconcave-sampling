import ColdStartV13.VisitSourceClockSymmetry
import ColdStartV13.VisitGeneralGainClock

namespace ColdStartV13.VisitGeneralSelectedField

open ContinuousLinearMap InnerProductSpace MeasureTheory Filter ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionClockMarker (momentumBlock)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitDerivativeBump (bumpLaw)
open ColdStartV13.VisitAdjointClockSymmetry (actual_momentumBlock_symmetric integral_symmetric)
open ColdStartV13.OUGradientBudget
open scoped ContDiff RealInnerProductSpace Gradient MeasureTheory

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Γ" => stdGaussian X
local notation "Op" => (X →L[ℝ] X)

def retainedBlock (w : ℝ→S→X) (t : ℝ→ℝ) (o x : X) (q : ℝ×X) : Op :=
  momentumBlock (w q.1) (x,observedPair (t q.1) (o,q.2))

def selectedBlock (w : ℝ→S→X) (t : ℝ→ℝ) (a : ℝ) (χ : ℝ→ℝ) (o x : X) : Op :=
  ∫ q : ℝ×X, retainedBlock w t o x q ∂(bumpLaw a χ).prod Γ

omit [DecidableEq I] in
theorem selectedBlock_adjoint_eq (K : ℝ→S→ℝ)
    (t : ℝ→ℝ) (a : ℝ) (χ : ℝ→ℝ) (x o : X)
    (hK : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (K p))
    (hI : Integrable (retainedBlock (fun p => momScore (K p)) t o x)
      ((bumpLaw a χ).prod Γ)) :
    (selectedBlock (fun p => momScore (K p)) t a χ o x).adjoint =
      selectedBlock (fun p => momScore (K p)) t a χ o x := by
  let μ := (bumpLaw a χ).prod Γ
  let A := retainedBlock (fun p => momScore (K p)) t o x
  have hK' : ∀ᵐ q : ℝ×X ∂μ, ContDiff ℝ 2 (K q.1) :=
    (measurePreserving_fst (μ:=bumpLaw a χ) (ν:=Γ)).quasiMeasurePreserving.ae hK
  have hh : ∀ᵐ q ∂μ, (A q).IsSymmetric := hK'.mono (fun q hq =>
    actual_momentumBlock_symmetric (K q.1) hq x (observedPair (t q.1) (o,q.2)))
  exact (integral_symmetric μ A hI hh).clm_adjoint_eq

#print axioms selectedBlock_adjoint_eq
end
end ColdStartV13.VisitGeneralSelectedField
