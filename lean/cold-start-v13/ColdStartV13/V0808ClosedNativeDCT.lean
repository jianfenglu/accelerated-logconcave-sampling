import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808ClosedNativeProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A fixed-p native integration step. The already measured open
physical polynomial need only be integrable under the same raw law;
it extends to the actual endpoints by continuity, without assuming
an independent endpoint-moment bound. -/
namespace ColdStartV13.V0808ClosedNativeDCT
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808ClosedNativeChart (slice)
open ColdStartV13.V0808ClosedNativeProduct (product output joint)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => X×ArraySpace (n+1) d
local notation "I" => Icc (0:ℝ) (1/2)

theorem actual (C : Data d) (P : Measure X) [IsProbabilityMeasure P]
    (f : S→ℝ) (hf : ContDiff ℝ 2 f) (hfP : ∀y,0<f y) (α : ℝ)
    (μ : Measure S) (A : S→ℝ) (hA : Integrable A μ)
    (hB : ∀ t∈Ioo (0:ℝ) (1/2),∀y,‖product C P f α (t,y)‖≤A y)
    (e : ℝ→S≃S) (he : ∀t∈I,(∀y,e t y=slice C t y) ∧
      ContDiff ℝ 3 (e t) ∧ ContDiff ℝ 3 (e t).symm) :
    ContinuousOn (fun t=>∫ y,output P f α t (e t) y ∂μ.map (slice C t)) I := by
  let G := fun t y=>product C P f α (t,y)
  have hG : ContinuousOn (Function.uncurry G) (I ×ˢ (univ : Set S)) :=
    V0808ClosedNativeProduct.continuous C P f hf hfP α
  have hCY (t : ℝ) (ht : t∈I) : Continuous (G t) := by
    apply continuousOn_univ.mp
    exact hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _=>⟨ht,mem_univ _⟩)
  have hCT (y : S) : ContinuousOn (fun t=>G t y) I :=
    hG.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht=>⟨ht,mem_univ _⟩)
  have hClosed (t : ℝ) (ht : t∈I) (y : S) : ‖G t y‖≤A y := by
    let W := I ∩ (fun r : ℝ=>‖G r y‖) ⁻¹' Iic (A y)
    have hW : IsClosed W := (hCT y).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hSub : Ioo (0:ℝ) (1/2) ⊆ W := fun r hr=>⟨⟨hr.1.le,hr.2.le⟩,hB r hr y⟩
    have hCl := hW.closure_subset_iff.mpr hSub
    rw [closure_Ioo (by norm_num : (0:ℝ)≠1/2)] at hCl
    exact (hCl ht).2
  have hMean : ContinuousOn (fun t=>∫y,G t y ∂μ) I :=
    continuousOn_of_dominated (fun t ht=>(hCY t ht).aestronglyMeasurable)
      (fun t ht=>ae_of_all _ (hClosed t ht)) hA (ae_of_all _ hCT)
  apply hMean.congr
  intro t ht
  obtain ⟨hEq,hS,hInv⟩ := he t ht
  have hG' : output P f α t (e t)=G t ∘ (e t).symm := by
    funext y
    have h := V0808ClosedNativeProduct.exact_product C P f hf hfP α ht (e t)
      hEq hS hInv ((e t).symm y)
    rw [←hEq,Equiv.apply_symm_apply] at h
    exact h
  have hOut : Continuous (output P f α t (e t)) := hG'.symm ▸ (hCY t ht).comp hInv.continuous
  have hT : Continuous (slice (n:=n) C t) := by
    rw [show slice (n:=n) C t=(e t : S→S) from (funext hEq).symm]
    exact hS.continuous
  calc
    _ = ∫y,output P f α t (e t) (slice C t y) ∂μ :=
      integral_map hT.measurable.aemeasurable hOut.aestronglyMeasurable
    _ = _ := integral_congr_ae (ae_of_all _ (V0808ClosedNativeProduct.exact_product C P f hf hfP α ht (e t)
      hEq hS hInv))

end
end ColdStartV13.V0808ClosedNativeDCT

#assert_standard_axioms ColdStartV13.V0808ClosedNativeDCT.actual
#print axioms ColdStartV13.V0808ClosedNativeDCT.actual
