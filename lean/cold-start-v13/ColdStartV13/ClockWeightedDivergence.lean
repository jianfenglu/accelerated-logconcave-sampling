import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! Haar-normalized weighted IBP for a vector field in the physical
product coordinate. No Hilbert norm is imposed on the product;
divergence is the actual trace of its derivative. -/
namespace ColdStartV13.ClockWeightedDivergence
open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [MeasurableSpace B] [BorelSpace B]

def law (base : Measure B) (U : B→ℝ) : Measure B := base.tilted (fun z => -U z)

def divergence (g : B→B) (z : B) : ℝ :=
  LinearMap.trace ℝ B (fderiv ℝ g z).toLinearMap

theorem scalar_weighted_ibp (base : Measure B) [base.IsAddHaarMeasure]
    (U g : B→ℝ) (v : B) (hU : Differentiable ℝ U) (hg : Differentiable ℝ g)
    (hZ : Integrable (fun x => Real.exp (-U x)) base)
    (hScore : MemLp (fun x => fderiv ℝ U x v) 2 (law base U))
    (hg2 : MemLp g 2 (law base U))
    (hd : Integrable (fun x => fderiv ℝ g x v) (law base U)) :
    (∫ x, fderiv ℝ g x v ∂(law base U)) = ∫ x, fderiv ℝ U x v * g x ∂(law base U) := by
  let e := fun x : B => Real.exp (-U x)
  have hq : IsProbabilityMeasure (law base U) := isProbabilityMeasure_tilted hZ
  have he (x : B) : HasFDerivAt e (-(e x) • fderiv ℝ U x) x := by
    simpa only [e, Pi.neg_apply, smul_neg, neg_smul] using ((hU x).hasFDerivAt.neg.exp)
  have hF : (fun x => fderiv ℝ e x v * g x) =
      fun x => -(e x * (fderiv ℝ U x v * g x)) := by
    funext x
    rw [(he x).fderiv]
    simp only [smul_apply,smul_eq_mul]
    ring
  have hI₁ : Integrable (fun x => fderiv ℝ e x v * g x) base := by
    rw [hF]
    exact ((integrable_tilted_iff hZ _).mp (hScore.integrable_mul hg2)).neg
  have hI₂ : Integrable (fun x => e x * fderiv ℝ g x v) base :=
    (integrable_tilted_iff hZ _).mp hd
  have hI₃ : Integrable (fun x => e x * g x) base :=
    (integrable_tilted_iff hZ _).mp (hg2.integrable (by norm_num))
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hI₁ hI₂ hI₃
    (fun x _ => (he x).differentiableAt) (fun x _ => hg x)
  rw [hF,integral_neg,neg_neg] at h
  have hN (f : B→ℝ) : (∫ x, f x ∂(law base U)) = (∫ x, e x * f x ∂base)/(∫ x, e x ∂base) := by
    rw [law, integral_tilted, ← integral_div]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change e x / (∫ x, e x ∂base) * f x = e x * f x / (∫ x, e x ∂base)
    ring
  rw [hN,hN,h]

omit [MeasurableSpace B] [BorelSpace B] in
theorem divergence_basis {g : B→B} (hg : Differentiable ℝ g) (z : B) :
    let b := Module.finBasis ℝ B
    divergence g z = ∑ i, fderiv ℝ (fun y => b.coord i (g y)) z (b i) := by
  intro b
  rw [divergence,LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  let c := (b.coord i).toContinuousLinearMap
  have hD := c.hasFDerivAt.comp z (hg z).hasFDerivAt
  change HasFDerivAt (fun y => b.coord i (g y)) _ z at hD
  rw [hD.fderiv,Matrix.diag_apply,LinearMap.toMatrix_apply]
  rfl

set_option maxHeartbeats 1100000 in
/-- Exact trace pairing for a genuine Gibbs law under three familiar
integrability envelopes: L² score, L² vector field, L¹ trace Jacobian
norm. Applied to J times velocity this is the weighted clock IBP. -/
theorem divergence_weighted_ibp (base : Measure B) [base.IsAddHaarMeasure]
    (U : B→ℝ) (g : B→B) (hU : Differentiable ℝ U) (hg : Differentiable ℝ g)
    (hZ : Integrable (fun x => Real.exp (-U x)) base)
    (hScore : MemLp (fderiv ℝ U) 2 (law base U))
    (hg2 : MemLp g 2 (law base U))
    (hD : Integrable (fun x => ‖fderiv ℝ g x‖) (law base U)) :
    (∫ x, divergence g x ∂(law base U)) = ∫ x, fderiv ℝ U x (g x) ∂(law base U) := by
  classical
  let b := Module.finBasis ℝ B
  let S (i : Fin (Module.finrank ℝ B)) := ContinuousLinearMap.apply ℝ ℝ (b i)
  let c (i : Fin (Module.finrank ℝ B)) := (b.coord i).toContinuousLinearMap
  let g_i (i : Fin (Module.finrank ℝ B)) := fun x => b.coord i (g x)
  have hs (i : Fin (Module.finrank ℝ B)) :
      MemLp (fun x => fderiv ℝ U x (b i)) 2 (law base U) := (S i).comp_memLp' hScore
  have hg_i (i : Fin (Module.finrank ℝ B)) : MemLp (g_i i) 2 (law base U) :=
    (c i).comp_memLp' hg2
  have hg_iD (i : Fin (Module.finrank ℝ B)) : Differentiable ℝ (g_i i) := (c i).differentiable.comp hg
  have hdi (i : Fin (Module.finrank ℝ B)) :
      Integrable (fun x => fderiv ℝ (g_i i) x (b i)) (law base U) := by
    have hMeas : Measurable (fun x => fderiv ℝ (g_i i) x (b i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.measurable.comp (measurable_fderiv ℝ _)
    refine (hD.const_mul (‖c i‖*‖b i‖)).mono' hMeas.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have hd := ((c i).hasFDerivAt.comp x (hg x).hasFDerivAt).fderiv
    change fderiv ℝ (g_i i) x = _ at hd
    rw [hd]
    change ‖c i (fderiv ℝ g x (b i))‖ ≤ _
    calc
      _ ≤ ‖c i‖*‖fderiv ℝ g x (b i)‖ := (c i).le_opNorm _
      _ ≤ ‖c i‖*(‖fderiv ℝ g x‖*‖b i‖) :=
        mul_le_mul_of_nonneg_left ((fderiv ℝ g x).le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have hEin (i : Fin (Module.finrank ℝ B)) :=
    scalar_weighted_ibp base U (g_i i) (b i) hU (hg_iD i) hZ (hs i) (hg_i i) (hdi i)
  have hright (x : B) : fderiv ℝ U x (g x) = ∑ i, fderiv ℝ U x (b i)*g_i i x := by
    conv_lhs => rw [← b.sum_repr (g x),map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  simp_rw [divergence_basis hg,hright]
  rw [integral_finsetSum _ (fun i _ => hdi i)]
  rw [integral_finsetSum (f:=fun i x => fderiv ℝ U x (b i)*g_i i x) _
    (fun i _ => (hs i).integrable_mul (hg_i i))]
  exact Finset.sum_congr rfl fun i _ => hEin i

end
end ColdStartV13.ClockWeightedDivergence
