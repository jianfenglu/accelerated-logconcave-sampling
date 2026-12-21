import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808ClosedNativeDCT
import ColdStartV13.V0808ClosedReferenceFirst
import ColdStartV13.VisitActualMovingChartControls
import ColdStartV13.VisitMovingEulerianPrices
import ColdStartV13.VisitNativeObservedMoment

/-! Qualitative closed-clock continuity and L¹ of the actual signed
pairing, using only first spatial log-gradient growth. The original
fixed raw measure, original closed chart and original half-clock
reference are unchanged. -/
namespace ColdStartV13.V0808ClosedPairFirstDCT
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped BigOperators Topology
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitNativeAncestralDensity (vol)
open ColdStartV13.V0808ClosedNativeChart (slice root)
open ColdStartV13.V0808ClosedNativeProduct (product output positionDir spareDir joint)
open ColdStartV13.V0808ClosedNativeReference (logRef)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitActualMovingChartControls (IntTime closed_mem)
open ColdStartV13.VisitMovingChartControls (Controls)
open ColdStartV13.VisitTimeChartJacobi (vel)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitFullArrayChart (positive_C2_density_of_chart)
open ColdStartV13.VisitFamilyPoly
open ColdStartV13.VisitJetPolyPrice (Grows)
open ColdStartV13.VisitTranslatedPolyIntegral (poly_int)
open ColdStartV13.VisitNativeObservedMoment (finite_of_moment)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitSparePhysical (basis_unit)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => X×ArraySpace (n+1) d
local notation "I" => Icc (0:ℝ) (1/2)

theorem actual (C : Data d) (P : Measure X) [IsProbabilityMeasure P]
    (f : S→ℝ) (hf : ContDiff ℝ 2 f) (hfP : ∀y,0<f y)
    (hr : Grows (fderiv ℝ (Real.log ∘ f))) (α : ℝ)
    (μ : Measure S) (hμ : HasMoment μ)
    (e : ℝ→S≃S) (he : ∀t∈I,(∀y,e t y=slice C t y) ∧
      ContDiff ℝ 3 (e t) ∧ ContDiff ℝ 3 (e t).symm) :
    ContinuousOn (fun t=>∫y,output P f α t (e t) y ∂μ.map (slice C t)) I ∧
      ∀t∈I,Integrable (output P f α t (e t)) (μ.map (slice C t)) := by
  let R := root (d:=d) (n:=n)
  let e₀ := fun t : IntTime=>e t.val
  let v := fun t : IntTime=>vel (joint (d:=d) (n:=n) C) t.val
  have hA : 90≤C.A := by have := C.hA;omega
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit _)
  have hc : Controls e₀ v := VisitActualMovingChartControls.actual hA C.k16 rfl C.cut
    C.hk C.hsc C.hU C.hlip C.x₀ C.hmode R hR e₀ (fun t=>(he t.val (closed_mem t)).1)
  let L := fun (t : IntTime) (z : S)=>Real.log (obs (e₀ t) f z)-logRef P (t.val,z)
  have hObs := VisitMovingEulerianPrices.observed hc f (hf.differentiable (by norm_num)) hfP hr
  obtain ⟨A,hAP,hRef⟩ := V0808ClosedReferenceFirst.actual (n:=n) P
  have hRef' : Family (fun (t : IntTime) (z : S)=>fderiv ℝ (fun w : S=>logRef P (t.val,w)) z) :=
    ⟨A,hAP,fun t z=>hRef ⟨t.val,closed_mem t⟩ z⟩
  have hD (t : IntTime) (z : S) :
      fderiv ℝ (L t) z =
        fderiv ℝ (Real.log ∘ obs (e₀ t) f) z-fderiv ℝ (fun w : S=>logRef P (t.val,w)) z := by
    let m := vol d (n+1)
    let : m.IsAddHaarMeasure := by unfold m vol;infer_instance
    have hh := positive_C2_density_of_chart m (e₀ t) (hc.sm t) (hc.invsm t) f hf hfP
    have hp := ((hh.2.1.log (fun y=>(hh.2.2 y).ne')).differentiable (by norm_num) z).hasFDerivAt
    have hq : DifferentiableAt ℝ (fun w : S=>logRef P (t.val,w)) z := by
      have hZ : ContDiff ℝ 2 (fun w : S=>(t.val,w)) := contDiff_const.prodMk contDiff_id
      exact ((V0808ClosedNativeReference.actual (n:=n) P t.val (closed_mem t) z).comp z
        hZ.contDiffAt).differentiableAt (by norm_num)
    exact (hp.sub hq.hasFDerivAt).fderiv
  have hF : Family (fun (t : IntTime) (z : S)=>fderiv ℝ (L t) z) := by
    simp only [hD]
    exact hObs.sub hRef'
  let g := fun (i : Fin d) (t : IntTime) (y : S)=>
    dir (L t) (positionDir i) (e₀ t y)*dir (L t) (spareDir α i) (e₀ t y)
  have hg (i : Fin d) : Family (g i) :=
    ((hF.apply (Family.const (positionDir i))).mul
      (hF.apply (Family.const (spareDir α i)))).pull hc.growth.1
  have hSum (s : Finset (Fin d)) : Family (fun t y=>∑ i∈s,g i t y) := by
    induction s using Finset.induction_on with
    | empty =>
      have hZero : Family (fun (_t : IntTime) (_y : S)=>(0:ℝ)) := Family.const 0
      simpa only [Finset.sum_empty] using hZero
    | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hg i).add ih
  have hEq : (fun (t : IntTime) (y : S)=>product C P f α (t.val,y)) =
      (fun t y=>∑ i : Fin d,g i t y) := by
    funext t y
    obtain ⟨hE,hS,hI⟩ := he t.val (closed_mem t)
    have h := V0808ClosedNativeProduct.exact_product C P f hf hfP α (closed_mem t)
      (e t.val) hE hS hI y
    rw [←hE] at h
    exact h.symm
  obtain ⟨B,hB,m,hBound⟩ :=
    (show Family (fun (t : IntTime) (y : S)=>product C P f α (t.val,y)) from
      hEq.symm ▸ hSum Finset.univ).bound
  let K := fun y : S=>B*(1+‖y‖)^m
  let : IsFiniteMeasure μ := finite_of_moment hμ
  have hK (y : S) : 0≤K y := by unfold K;positivity
  have hKI : Integrable K μ := poly_int hμ
    ⟨B,hB,m,fun y=>(Real.norm_of_nonneg (hK y)).le⟩ (by unfold K;fun_prop)
  have hOpen (t : ℝ) (ht : t∈Ioo (0:ℝ) (1/2)) (y : S) :
      ‖product C P f α (t,y)‖≤K y := hBound ⟨t,ht⟩ y
  refine ⟨V0808ClosedNativeDCT.actual C P f hf hfP α μ K hKI hOpen e he,?_⟩
  let G := fun t y=>product C P f α (t,y)
  have hG : ContinuousOn (Function.uncurry G) (I ×ˢ (univ : Set S)) :=
    V0808ClosedNativeProduct.continuous C P f hf hfP α
  intro t ht
  have hGY : Continuous (G t) := continuousOn_univ.mp
    (hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _=>⟨ht,mem_univ _⟩))
  have hB' (y : S) : ‖G t y‖≤K y := by
    have hT : ContinuousOn (fun u=>G u y) I :=
      hG.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hu=>⟨hu,mem_univ _⟩)
    let W := I ∩ (fun r : ℝ=>‖G r y‖) ⁻¹' Iic (K y)
    have hW : IsClosed W := hT.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hSub : Ioo (0:ℝ) (1/2) ⊆ W := fun r hr=>⟨⟨hr.1.le,hr.2.le⟩,hOpen r hr y⟩
    have hCl := hW.closure_subset_iff.mpr hSub
    rw [closure_Ioo (by norm_num : (0:ℝ)≠1/2)] at hCl
    exact (hCl ht).2
  have hI : Integrable (G t) μ := hKI.mono' hGY.aestronglyMeasurable (ae_of_all _ hB')
  obtain ⟨hE,hS,hInv⟩ := he t ht
  have hOut : output P f α t (e t)=G t ∘ (e t).symm := by
    funext y
    have h := V0808ClosedNativeProduct.exact_product C P f hf hfP α ht (e t)
      hE hS hInv ((e t).symm y)
    rw [←hE,Equiv.apply_symm_apply] at h
    exact h
  have hT : Continuous (slice (n:=n) C t) := by
    rw [show slice (n:=n) C t=(e t : S→S) from (funext hE).symm]
    exact hS.continuous
  have hO : Continuous (output P f α t (e t)) := hOut.symm ▸ hGY.comp hInv.continuous
  apply (integrable_map_measure hO.aestronglyMeasurable hT.measurable.aemeasurable).mpr
  refine hI.congr (ae_of_all _ (fun y=>?_))
  exact (V0808ClosedNativeProduct.exact_product C P f hf hfP α ht (e t) hE hS hInv y).symm

end
end ColdStartV13.V0808ClosedPairFirstDCT

#assert_standard_axioms ColdStartV13.V0808ClosedPairFirstDCT.actual
#print axioms ColdStartV13.V0808ClosedPairFirstDCT.actual
