import ColdStartV13.VisitMatrixPosterior
import ColdStartV13.VisitRidgeContinuity
import ColdStartV13.VisitMatrixConditionalEntropy

/-! Genuine finite OU entropy decrement for the regularized matrix mark. -/
namespace ColdStartV13.VisitMatrixOUDrop
open Finset Real InnerProductSpace MeasureTheory ProbabilityTheory ContinuousLinearMap Filter
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitTransformedOU
open ColdStartV13.VisitMatrixPosterior ColdStartV13.VisitPosteriorStep
open ColdStartV13.VisitRegularizedKlein ColdStartV13.VisitRidgeContinuity
open ColdStartV13.VisitMatrixConditionalEntropy
open ColdStartV13.OUJointMark ColdStartV13.OUIntegratedMark ColdStartV13.HeatMarkCoupling
open scoped RealInnerProductSpace MeasureTheory ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 350000

variable {I E : Type*} [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Vec" I:max => (EuclideanSpace ℝ I)
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Ops" I:max => ((Vec I) →L[ℝ] (Vec I))
local notation "Ω" => (E×E)×E

open private measurable_early measurable_late from ColdStartV13.HeatMarkCoupling

def matrixEntropyAtHeat (p : Measure E) (f : E → Mat I) (η v : ℝ) : ℝ :=
  ∫ z : Ω, ridgeEntropy η (heatMark p f (v,early v z)) ∂coupledLaw p

theorem matrix_heat_entropy_decrement (p : Measure E) [IsProbabilityMeasure p] (f : E → Mat I)
    (hf : StronglyMeasurable f) {C : ℝ} (hB : ∀ x, ‖f x‖ ≤ C)
    (hPSD : ∀ x, isPSDContraction (f x)) {η : ℝ} (hη : 0 < η)
    (H K : ℝ)
    (hEntropy : ∀ A : Mat I, isPSDContraction A → ‖A‖ ≤ C → |ridgeEntropy η A| ≤ H)
    (hTangent : ∀ A : Mat I, isPSDContraction A → ‖A‖ ≤ C → ‖toCoordinates (ridgeTangent η A)‖ ≤ K)
    {v s : ℝ} (hv : 0 < v) (hs : 0 < s) :
    Integrable (fun z : Ω => ‖rootCoordinates η (heatMark p f (v,early v z)) -
      rootCoordinates η (heatMark p f (v+s,late v s z))‖^2) (coupledLaw p) ∧
    (∫ z : Ω, ‖rootCoordinates η (heatMark p f (v,early v z)) -
      rootCoordinates η (heatMark p f (v+s,late v s z))‖^2 ∂coupledLaw p) ≤
      matrixEntropyAtHeat p f η v-matrixEntropyAtHeat p f η (v+s) := by
  let μ := coupledLaw p
  let : IsProbabilityMeasure μ := by unfold μ coupledLaw; infer_instance
  let A := fun z : Ω => heatMark p f (v,early v z)
  let B := fun z : Ω => heatMark p f (v+s,late v s z)
  let Φ := ridgeEntropy (I := I) η
  let Ψ := fun D : Mat I => toCoordinates (ridgeTangent η D)
  have hw := add_pos hv hs
  have hLate := measurable_late (E:=E) v s
  have hEarly := measurable_early (E:=E) v
  have hfm : Integrable f p := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hB)
  have hPSD' (q : ℝ) (hq : 0 < q) (y : E) :
      isPSDContraction (heatMark p f (q,y)) ∧ ‖heatMark p f (q,y)‖ ≤ C :=
    heat_mark_psd_contraction p f hf hB hPSD hq y
  have hD (q : ℝ) (hq : 0 < q) (y : E) :
      ContinuousAt (fun y : E => heatMark p f (q,y)) y :=
    (heatMark_differentiableAt hfm (z := (q,y)) hq).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt
  have hF (q : ℝ) (hq : 0 < q) :
      Continuous (fun y : E => Φ (heatMark p f (q,y))) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hY := (hPSD' q hq y).1
    exact ContinuousAt.comp' (f := fun y : E => heatMark p f (q,y))
      (ridgeEntropy_continuousAt hη _ hY.1 (fun x => (hY.2 x).1)) (hD q hq y)
  have hK (q : ℝ) (hq : 0 < q) :
      Continuous (fun y : E => Ψ (heatMark p f (q,y))) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hY := (hPSD' q hq y).1
    have hC := ContinuousAt.comp' (f := fun y : E => heatMark p f (q,y))
      (ridgeTangent_continuousAt hη _ hY.1 (fun x => (hY.2 x).1)) (hD q hq y)
    exact ContinuousAt.comp' (f := fun y : E => ridgeTangent η (heatMark p f (q,y)))
      toCoordinates.continuous.continuousAt hC
  have hRoot (q : ℝ) (hq : 0 < q) :
      Continuous (fun y : E => rootCoordinates η (heatMark p f (q,y))) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hY := (hPSD' q hq y).1
    exact ContinuousAt.comp' (f := fun y : E => heatMark p f (q,y))
      (rootCoordinates_differentiableAt hη _ hY.1 (fun x => (hY.2 x).1)).continuousAt (hD q hq y)
  have hAI : Integrable A μ := Integrable.of_bound
    ((continuous_iff_continuousAt.mpr (hD v hv)).measurable.comp hEarly).aestronglyMeasurable C
    (ae_of_all _ fun z => (hPSD' v hv (early v z)).2)
  have hBI : Integrable B μ := Integrable.of_bound
    ((continuous_iff_continuousAt.mpr (hD (v+s) hw)).measurable.comp hLate).aestronglyMeasurable C
    (ae_of_all _ fun z => (hPSD' (v+s) hw (late v s z)).2)
  have hPhiA : Integrable (fun z => Φ (A z)) μ := Integrable.of_bound
    (((hF v hv).measurable.comp hEarly).aestronglyMeasurable) H
    (ae_of_all _ fun z => hEntropy _ (hPSD' v hv (early v z)).1 (hPSD' v hv (early v z)).2)
  have hPhiB : Integrable (fun z => Φ (B z)) μ := Integrable.of_bound
    (((hF (v+s) hw).measurable.comp hLate).aestronglyMeasurable) H
    (ae_of_all _ fun z => hEntropy _ (hPSD' (v+s) hw (late v s z)).1 (hPSD' (v+s) hw (late v s z)).2)
  have hRootMeas : Measurable (fun z => ‖rootCoordinates η (A z)-rootCoordinates η (B z)‖^2) :=
    ((((hRoot v hv).measurable.comp hEarly).sub ((hRoot (v+s) hw).measurable.comp hLate)).norm.pow_const 2)
  have hLaw := heat_mark_conditional_step p hf hfm hv hs
  have hLat := heat_mark_late_marginal p hv.le hs.le
  have hSame : (∫ z, Φ (B z) ∂μ) = matrixEntropyAtHeat p f η (v+s) := by
    unfold matrixEntropyAtHeat
    change (∫ z, Φ (heatMark p f (v+s,late v s z)) ∂μ) =
      ∫ z, Φ (heatMark p f (v+s,early (v+s) z)) ∂μ
    rw [←integral_map hLate.aemeasurable (hF (v+s) hw).aestronglyMeasurable,
      hLat,integral_map (measurable_early _).aemeasurable (hF (v+s) hw).aestronglyMeasurable]
  let m := (inferInstance : MeasurableSpace E).comap (late v s)
  have hm := hLate.comap_le
  let AE := fun (i : I×I) z => A z i
  let BE := fun (i : I×I) z => B z i
  let KE := fun (i : I×I) z => Ψ (B z) (i.2,i.1)
  have hBE (i : I×I) : StronglyMeasurable[m] (BE i) :=
    (((EuclideanSpace.proj i).continuous.comp
      (continuous_iff_continuousAt.mpr (hD (v+s) hw))).measurable.comp
        (comap_measurable (late v s))).stronglyMeasurable
  have hKE (i : I×I) : StronglyMeasurable[m] (KE i) :=
    (((EuclideanSpace.proj (i.2,i.1)).continuous.comp (hK (v+s) hw)).measurable.comp
      (comap_measurable (late v s))).stronglyMeasurable
  have hProj (i : I×I) : μ[AE i | m] =ᵐ[μ] BE i := by
    have h1 := (EuclideanSpace.proj i).comp_condExp_comm (m := m) hAI
    have h2 := hLaw.mono (fun z hz => congrArg (fun D : Mat I => D i) hz)
    exact h1.symm.trans h2
  have hAei (i : I×I) : Integrable (AE i) μ := by
    change Integrable (fun z => (EuclideanSpace.proj (𝕜 := ℝ) i) (A z)) μ
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hAI
  have hBei (i : I×I) : Integrable (BE i) μ := by
    change Integrable (fun z => (EuclideanSpace.proj (𝕜 := ℝ) i) (B z)) μ
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hBI
  have hMix (i : I×I) : Integrable (KE i*(AE i-BE i)) μ := by
    have hKBound : ∀ z, ‖KE i z‖ ≤ K := by
      intro z
      exact (PiLp.norm_apply_le (Ψ (B z)) (i.2,i.1)).trans
        (hTangent _ (hPSD' (v+s) hw (late v s z)).1 (hPSD' (v+s) hw (late v s z)).2)
    refine ((hAei i).sub (hBei i)).norm.const_mul K |>.mono' ?_ ?_
    · exact ((hKE i).mono hm).aestronglyMeasurable.mul
        (((hAei i).sub (hBei i)).aestronglyMeasurable)
    · filter_upwards with z
      simp only [Pi.mul_apply,norm_mul,Pi.sub_apply]
      exact mul_le_mul_of_nonneg_right (hKBound z) (norm_nonneg _)
  have hG := expected_klein_after_projection μ hm AE BE KE hAei hBei
    (fun i => (hKE i).aestronglyMeasurable) hProj hBE hMix
    (fun z => ‖rootCoordinates η (A z)-rootCoordinates η (B z)‖^2)
    (fun z => Φ (A z)) (fun z => Φ (B z)) hRootMeas.aestronglyMeasurable
    (Eventually.of_forall (fun _ => sq_nonneg _)) hPhiA hPhiB
    (Eventually.of_forall (fun z =>
      two_mark_klein hη (A z) (B z) (hPSD' v hv (early v z)).1.1
        (hPSD' (v+s) hw (late v s z)).1.1
        (fun x => ((hPSD' v hv (early v z)).1.2 x).1)
        (fun x => ((hPSD' (v+s) hw (late v s z)).1.2 x).1)))
  rw [hSame] at hG
  exact hG

end
end ColdStartV13.VisitMatrixOUDrop
