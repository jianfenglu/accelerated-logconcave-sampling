import ColdStartV13.VisitHardAdjointCommute
import ColdStartV13.VisitGeneralHField
namespace ColdStartV13.VisitGeneralHardCommute
set_option maxSynthPendingDepth 24
set_option synthInstance.maxSize 4096
open MeasureTheory ProbabilityTheory Real Finset InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR sourceR_fderiv)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitMatrixPositionCutoff (localDiv)
open scoped RealInnerProductSpace Gradient ENNReal
noncomputable section
variable {I K : Type*} [Fintype I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => (X×X)
local notation "Op" => (X→L[ℝ]X)
local notation "DOp" => (X→L[ℝ]Op)
local notation "Γ" => stdGaussian X


open ColdStartV13.VisitHardAdjointCommute
theorem selected_adjoint_eq_average (J : X→ℝ) (N : X→Y→L[ℝ]X) (hN : Differentiable ℝ N)
    (w : ℝ→S→X) (t : ℝ→ℝ) (a : ℝ) (χ : ℝ→ℝ) (x o : X)
    (hχ : ∀ p, χ p ≤ 1)
    (hw : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (w p))
    (he : positionEnvelope ((bumpLaw a χ).prod Γ) (VisitGeneralHField.block w t o) x) :
    let ρ := (bumpLaw a χ).prod Γ
    let T := VisitGeneralSelectedScore.chosen w t a χ o
    let δ := fun q : ℝ×X => localDiv (std (I:=I)) (gradient J)
      (sourceR N (fun y => VisitGeneralHField.block w t o y q)) x
    Integrable δ ρ ∧ localDiv (std (I:=I)) (gradient J) (sourceR N T) x = ∫ q, δ q ∂ρ := by
  intro ρ T δ
  let _ : IsFiniteMeasure (bumpLaw a χ) := (bumpLaw_subprobability a χ hχ).1
  let B := VisitGeneralHField.block w t o x
  let D := fun q => fderiv ℝ (fun y => VisitGeneralHField.block w t o y q) x
  let Z := fun q => (B q,D q)
  obtain ⟨hB,hD,hT⟩ := VisitGeneralHField.chosen_hasFDerivAt w t a χ x o hw he
  have hI : Integrable Z ρ := (show Integrable B ρ from hB).prodMk (show Integrable D ρ from hD)
  have hval : (∫ q, Z q ∂ρ) = (T x,fderiv ℝ T x) := by
    rw [show fderiv ℝ T x = _ from hT.fderiv]
    exact integral_pair hB hD
  have hP : δ =ᵐ[ρ] fun q => jetPayoff J N x (Z q) := by
    have hh : ∀ᵐ q : ℝ×X ∂ρ, ContDiff ℝ 2 (w q.1) :=
      (measurePreserving_fst (μ:=bumpLaw a χ) (ν:=Γ)).quasiMeasurePreserving.ae hw
    filter_upwards [hh] with q hq
    exact localDiv_jetPayoff J N _ x (hN x) (VisitGeneralHField.block_differentiable w t o q hq x)
  refine ⟨((jetPayoff J N x).integrable_comp hI).congr hP.symm,?_⟩
  rw [localDiv_jetPayoff J N T x (hN x) hT.differentiableAt,←hval,←(jetPayoff J N x).integral_comp_comm hI]
  exact integral_congr_ae hP.symm
end
end ColdStartV13.VisitGeneralHardCommute
#print axioms ColdStartV13.VisitGeneralHardCommute.selected_adjoint_eq_average
