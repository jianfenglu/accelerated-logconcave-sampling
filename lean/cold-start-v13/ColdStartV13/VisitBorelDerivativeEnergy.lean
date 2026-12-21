import ColdStartV13.GaussianHilbertSchmidt
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Borel Hilbert–Schmidt derivative energy for a jointly continuous
family, evaluated on a genuine measurable observation and integrated. -/
namespace ColdStartV13.VisitBorelDerivativeEnergy
open MeasureTheory Finset
open ColdStartV13.GaussianHilbertSchmidt
open scoped ENNReal

noncomputable section
variable {P E F Z : Type*} [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace Z]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
theorem hsSq_continuous : Continuous (hsSq (E:=E) (F:=F)) := by
  unfold hsSq
  exact continuous_finsetSum _ fun i _ =>
    ((ContinuousLinearMap.apply ℝ F ((stdOrthonormalBasis ℝ E) i)).continuous.norm.pow 2)

def derivativeEnergyAt (G : P → E → F) (Y : P×Z → E) (ζ : Measure Z) (p : P) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (2*hsSq (fderiv ℝ (G p) (Y (p,z)))) ∂ζ

theorem derivativeEnergyAt_measurable (G : P → E → F) (hG : Continuous (Function.uncurry G))
    (Y : P×Z → E) (hY : Measurable Y) (ζ : Measure Z) [SFinite ζ] :
    Measurable (derivativeEnergyAt G Y ζ) := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hD : Measurable (fun x : P×E => fderiv ℝ (G x.1) x.2) :=
    measurable_fderiv_with_param ℝ hG
  have hDP : Measurable (fun x : P×Z => fderiv ℝ (G x.1) (Y x)) :=
    hD.comp (measurable_fst.prodMk hY)
  have hH : Measurable (fun x : P×Z => (2:ℝ)*hsSq (fderiv ℝ (G x.1) (Y x))) :=
    (hsSq_continuous.measurable.comp hDP).const_mul 2
  exact hH.ennreal_ofReal.lintegral_prod_right'

end
end ColdStartV13.VisitBorelDerivativeEnergy
