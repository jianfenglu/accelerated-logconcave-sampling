import ColdStartV13.V0808MixedT4NativeLowerBlockTape
import ColdStartV13.V0808MixedT4RawScalarTape

/-! The actual unaveraged native block equals its Borel physical
representative a.e. on the full original tape. A measurable countable
density probe event justifies lifting the equality to product measure;
no parameter-indexed derivative is assumed jointly measurable. -/
namespace ColdStartV13.V0808MixedT4RawNativeAE
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitMatrixCoordinates (toOperator)
open ColdStartV13.VisitMomentumForm (qCoordinates)
open ColdStartV13.VisitMomentumRegression (absoluteGain physicalMomentumPotential physicalNoiseVariance physical_noise_lower)
open ColdStartV13.VisitPositionClockMarker (momentumBlock)
open ColdStartV13.VisitPhysicalMomentumMatrix (physicalMatrixObserver fibreQ_is_actual)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe)
open ColdStartV13.V0808InitialHeldSideHaar (restore)
open ColdStartV13.V0808InitialCanonicalUpperContinuous (row)
open ColdStartV13.V0808MixedT4PhysicalLower (K retained spareDensity point_block)
open ColdStartV13.V0808MixedT4NativeLowerSections
  (lower physical lower_meas physical_meas pinned_factor lower_read lower_continuous physical_continuous on_original_sections)
open ColdStartV13.V0808MixedT4NativeQ (w retained_mass_bounds)
open ColdStartV13.V0808MixedT4RawMatrixFourth (rawBlock)
open ColdStartV13.V0808MixedT4RawMatrixTape (tapeBlock)
open ColdStartV13.V0808MixedT4RawScalarTape (Ret High Arg lowerWindow originalHigh originalTape)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

private theorem probes_joint {P R Y : Type*}
    [MeasurableSpace P] [MeasurableSpace R] [MeasurableSpace Y]
    (ρ : Measure P) [SFinite ρ] (τ : Measure R) [SFinite τ]
    (F G : (P×R)→Y→ℝ) (mF : Measurable (Function.uncurry F))
    (mG : Measurable (Function.uncurry G)) (u : ℕ→Y)
    (hEq : ∀ᵐ r ∂τ,∀ᵐ p ∂ρ,∀ o,F (p,r) o=G (p,r) o) :
    ∀ᵐ q ∂ρ.prod τ,∀ n,F q (u n)=G q (u n) := by
  let Z := fun q : P×R=>∀ n,F q (u n)=G q (u n)
  have mZ : MeasurableSet {q | Z q} := by
    have heq : {q | Z q}=⋂ n : ℕ,{q : P×R | F q (u n)=G q (u n)} := by
      ext q
      simp [Z]
    rw [heq]
    exact MeasurableSet.iInter (fun n=>measurableSet_eq_fun
      (mF.comp (measurable_id.prodMk measurable_const))
      (mG.comp (measurable_id.prodMk measurable_const)))
  have hZ : ∀ᵐ r ∂τ,∀ᵐ p ∂ρ,Z (p,r) :=
    hEq.mono (fun _ hr=>hr.mono (fun _ hp n=>hp (u n)))
  have hFront : ∀ᵐ p ∂ρ,∀ᵐ r ∂τ,Z (p,r) := (Measure.ae_ae_comm mZ).2 hZ
  exact (Measure.ae_prod_iff_ae_ae mZ).2 hFront

theorem retained_precision (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (ha : 10≤a)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rv : D.Factor E v) :
    ∀ᵐ q : ℝ×Ret D ∂(lowerWindow a).prod (retained D E),∀ o,
      momentumBlock (w D E t q.2.2 q.1) (q.2.1,o) =
        toOperator (qCoordinates (physicalMomentumPotential ((K D rv) q.2) D.retainedMass q.1) o) := by
  let ρ := lowerWindow a
  let : IsFiniteMeasure ρ := by unfold ρ lowerWindow; infer_instance
  let τ := retained D E
  let κ := K D rv
  let : IsProbabilityMeasure τ := rv.retainedProb
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  obtain ⟨_,_,_,_,_,_,_,_,_,hE,hEi⟩ := V0808InitialPositionSelectedChart.actual D.C ht D.root E he
  let F : (ℝ×Ret D)→X→ℝ := lower D E
  let G : (ℝ×Ret D)→X→ℝ := physical D κ
  have mF : Measurable (Function.uncurry F) := lower_meas D hξ E hEi
  have mG : Measurable (Function.uncurry G) := physical_meas D κ
  have hSections : ∀ᵐ r ∂τ,∀ᵐ p ∂ρ,∀ o,F (p,r) o=G (p,r) o :=
    on_original_sections D hξ hpaths ht ha E he hE hEi rv hc hc'
  let u : ℕ→X := TopologicalSpace.denseSeq X
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq X
  have hJoint := probes_joint ρ τ F G mF mG u hSections
  have hWin : ∀ᵐ q : ℝ×Ret D ∂ρ.prod τ,q.1∈Icc a (a+1) :=
    (Measure.quasiMeasurePreserving_fst (μ:=ρ) (ν:=τ)).ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hJoint,hWin] with q hq hp
  have hp0 := ha.trans hp.1
  obtain ⟨rp,hf⟩ := pinned_factor D hξ hpaths ht hp0 E he hE hEi
  have hN : 0<physicalNoiseVariance D.retainedMass q.1 :=
    (show 0<1/(2*q.1) by positivity).trans_le (physical_noise_lower hc hc' hp0)
  have hProbe : lower D E q ∘ u=physical D κ q ∘ u := funext hq
  have hAll : lower D E q=physical D κ q :=
    hu.equalizer (lower_continuous D rp hf q.2) (physical_continuous D κ hN q.2) hProbe
  intro o
  have hExact : ∀ z,rp.fullDensity (restore D.spare (q.2.2,(q.2.1,z))) /
      row D.spare q.2.2 rp.fullDensity q.2.1=spareDensity D κ q.1 q.2 z :=
    fun z=>(lower_read D rp hf q.2 z).symm.trans (congrFun hAll z)
  unfold w
  rw [←hf]
  exact point_block D rp rv hp0 hc hc' ht q.2 hExact o

def nativeBlock (D : Inputs d) (E : D.Ambient≃D.Ambient) (t v : ℝ) (q : Arg D) : X→L[ℝ]X :=
  let r := q.2.1.1
  let o := physicalMatrixObserver (I:=Fin d) D.retainedMass v (q.1,(q.2.1.2,q.2.2))
  momentumBlock (w D E t r.2 q.1) (r.1,o)

theorem on_original_tape (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (ha : 10≤a)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rv : D.Factor E v) :
    nativeBlock D E t v =ᵐ[originalTape D a rv] tapeBlock (K D rv) D.retainedMass v := by
  let ρ := lowerWindow a
  let : IsFiniteMeasure ρ := by unfold ρ lowerWindow; infer_instance
  let τ := retained D E
  let Γ := originalHigh D rv
  let γ := stdGaussian X
  let κ := K D rv
  let : IsProbabilityMeasure τ := rv.retainedProb
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  let : IsProbabilityMeasure Γ := by
    change IsProbabilityMeasure (τ ⊗ₘ observe κ (absoluteGain D.retainedMass v))
    infer_instance
  let : IsProbabilityMeasure γ := by unfold γ; infer_instance
  let : SFinite (Γ.prod γ) := inferInstance
  have hΓfst : Γ.map Prod.fst=τ := by
    change (τ ⊗ₘ observe κ (absoluteGain D.retainedMass v)).map Prod.fst=τ
    exact Measure.fst_compProd _ _
  have hGfst : (Γ.prod γ).map Prod.fst=Γ := by simp
  have hG : MeasurePreserving (Prod.fst : High D×X→High D) (Γ.prod γ) Γ :=
    ⟨measurable_fst,hGfst⟩
  have hR : MeasurePreserving (Prod.fst : High D→Ret D) Γ τ :=
    ⟨measurable_fst,hΓfst⟩
  let pr : Arg D→ℝ×Ret D := fun q=>(q.1,q.2.1.1)
  have hP : MeasurePreserving pr (originalTape D a rv) (ρ.prod τ) :=
    (MeasurePreserving.id ρ).prod (hR.comp hG)
  have hEq := retained_precision D hξ hpaths ht ha E he rv
  have hAt := ae_of_ae_map hP.measurable.aemeasurable (hP.map_eq.symm ▸ hEq)
  have hWin : ∀ᵐ q : Arg D ∂originalTape D a rv,q.1∈Icc a (a+1) :=
    (Measure.quasiMeasurePreserving_fst (μ:=ρ) (ν:=Γ.prod γ)).ae (ae_restrict_mem measurableSet_Icc)
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  filter_upwards [hAt,hWin] with q hq hp
  let r := q.2.1.1
  let o := physicalMatrixObserver (I:=Fin d) D.retainedMass v (q.1,(q.2.1.2,q.2.2))
  change momentumBlock (w D E t r.2 q.1) (r.1,o)=rawBlock (κ r) D.retainedMass q.1 o
  unfold rawBlock
  rw [fibreQ_is_actual (κ r) hc hc' (ha.trans hp.1) o]
  exact hq o

end
end ColdStartV13.V0808MixedT4RawNativeAE
#assert_standard_axioms ColdStartV13.V0808MixedT4RawNativeAE.retained_precision
#assert_standard_axioms ColdStartV13.V0808MixedT4RawNativeAE.on_original_tape
