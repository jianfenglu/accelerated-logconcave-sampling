import ColdStartV13.VisitStackScaledReadIdentity
import ColdStartV13.VisitStackLagIntegrated

namespace ColdStartV13.VisitStackScaledLagConsumer
open MeasureTheory ContinuousLinearMap Finset
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackScaledReadRows
open ColdStartV13.VisitStackScaledObservedRead ColdStartV13.VisitStackScheduleNativeProbe
open ColdStartV13.VisitStackNativeFibreChart ColdStartV13.VisitStackLagIntegrated
open scoped ContDiff
noncomputable section
variable {Ω E X : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {n : ℕ}
local notation "A" => Array E n

/-- The two original lag-score blocks, collected in their native
scaled Hilbert coordinates, cost the actual radius-weighted marks
without a dimension factor or a reciprocal path radius. -/
theorem actual_scaled_lag {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s)
    (hCut : B^2≤K) (hn : n≤K) (R : Radii n) (P : Program E n) (hFib : KnownFibres P)
    (hw : weightsOk (scaled R P)) (hb : smallBlocks (rowPrice B K hK) (scaled R P)) :
    ∃ e : E×A≃E×A,
      (∀ z,(e z).1=z.1 ∧ (e z).2=observedArray (scaled R P) z) ∧
      ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧
      ∀ (μ : Measure Ω) (point : Ω→E×A) (m : Ω→ReadIdx n→E) (g : Ω→X)
        (J : X→L[ℝ](E×A)) (_hJ : ‖J‖≤1),
        let f : E×A→Reads E n := fun y => readInputs (scaled R P) y.1 (e.symm y).2 y.2;
        (∀ᵐ w ∂μ, ∀ u,inner ℝ (g w) u=
          ∑ i,inner ℝ (m w i) ((takeRead i) ((fderiv ℝ f (point w)) (J u)))) →
        AEStronglyMeasurable (fun w=>‖g w‖^2) μ →
        (∀ i,Integrable (fun w=>‖m w i‖^2) μ) →
        (∫ w,‖g w‖^2 ∂μ)≤(3*(n:ℝ)+2)*(4*(2+2*(n:ℝ)))^2*∑ i,∫ w,‖m w i‖^2 ∂μ := by
  obtain ⟨e,he,hc,hi,hprice⟩ := scheduled_read hB hK hdy hCut hn R P hFib hw hb
  refine ⟨e,he,hc,hi,?_⟩
  intro μ point m g J hJ f h hg hm
  let L := (3*(n:ℝ)+2)*(4*(2+2*(n:ℝ)))^2
  let D := fun w=> (fderiv ℝ f (point w)).comp J
  let C := fun w i=>(takeRead i).comp (D w)
  have hD (w : Ω) : ‖D w‖≤4*(2+2*(n:ℝ)) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hprice (point w)) hJ (norm_nonneg J) (by positivity)).trans_eq (mul_one _))
  have hC : ∀ᵐ w ∂μ,(∑ i,‖(1:ℝ) • C w i‖^2)≤L :=
    Filter.Eventually.of_forall fun w=>by
      simp only [one_smul]
      exact coordinate_price (D w) (hD w)
  have h₀ : ∀ᵐ w ∂μ,∀ u,inner ℝ (g w) u=∑ i,inner ℝ (m w i) (C w i u) := h
  have hh := integrated_lag μ (fun (_:ReadIdx n)=>(1:ℝ)) (fun _=>by norm_num) C m g h₀ hC hg
    (fun i=>by simpa only [inv_one,one_smul] using hm i)
  simpa only [inv_one,one_smul,L] using hh

#print axioms actual_scaled_lag
end
end ColdStartV13.VisitStackScaledLagConsumer
