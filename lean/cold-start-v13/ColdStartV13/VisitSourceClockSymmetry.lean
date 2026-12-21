import ColdStartV13.VisitAdjointClockSymmetry
import ColdStartV13.VisitPositionClockMarker
import ColdStartV13.VisitPositionMixedScore

namespace ColdStartV13.VisitAdjointClockSymmetry

open ContinuousLinearMap InnerProductSpace MeasureTheory Filter ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitPositionMixedScore (momScore momScore_eq_gradient momScore_smooth)
open ColdStartV13.VisitDerivativeBump (bumpLaw)
open ColdStartV13.VisitRelativeScoreSlots (right)
open scoped ContDiff RealInnerProductSpace Gradient MeasureTheory
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Γ" => stdGaussian X
local notation "Op" => (X →L[ℝ] X)

omit [DecidableEq I] in
theorem actual_momentumBlock_symmetric (K : S → ℝ) (hK : ContDiff ℝ 2 K) (x o : X) :
    (momentumBlock (momScore K) (x,o)).IsSymmetric := by
  have hP : HasFDerivAt (fun t : X => (x,t)) (right (P:=X)) o :=
    (hasFDerivAt_const x o).prodMk (hasFDerivAt_id o)
  have hD := ((((momScore_smooth K hK).differentiable one_ne_zero) (x,o)).hasFDerivAt.comp o hP).fderiv
  change fderiv ℝ (fun t => momScore K (x,t)) o = momentumBlock (momScore K) (x,o) at hD
  rw [← hD]
  have he : (fun t => momScore K (x,t)) = gradient (fun t => K (x,t)) :=
    funext fun t => momScore_eq_gradient K (x,t) (hK.differentiable (by decide) (x,t))
  rw [he]
  exact gradientDerivative_symmetric _ (hK.comp (contDiff_const.prodMk contDiff_id)) o

omit [DecidableEq I] in
theorem actual_selectedBlock_adjoint_eq (K : ℝ → S → ℝ)
    (c a v : ℝ) (χ : ℝ → ℝ) (x o : X)
    (hK : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (K p))
    (hI : Integrable (retainedBlock (fun p => momScore (K p)) c v o x)
      ((bumpLaw a χ).prod Γ)) :
    (selectedBlock (fun p => momScore (K p)) c a v χ o x).adjoint =
      selectedBlock (fun p => momScore (K p)) c a v χ o x := by
  let μ := (bumpLaw a χ).prod Γ
  let A := retainedBlock (fun p => momScore (K p)) c v o x
  have hK' : ∀ᵐ q : ℝ × X ∂μ, ContDiff ℝ 2 (K q.1) :=
    (measurePreserving_fst (μ:=bumpLaw a χ) (ν:=Γ)).quasiMeasurePreserving.ae hK
  have hh : ∀ᵐ q ∂μ, (A q).IsSymmetric := hK'.mono (fun q hq =>
    actual_momentumBlock_symmetric (K q.1) hq x (lowerMomentum c v q.1 o q.2))
  exact (integral_symmetric μ A hI hh).clm_adjoint_eq

end
end ColdStartV13.VisitAdjointClockSymmetry

