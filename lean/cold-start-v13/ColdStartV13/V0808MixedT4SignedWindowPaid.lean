import ColdStartV13.V0808DirectT4ClockDivergenceGlobal
import ColdStartV13.V0808MixedT4NativeQUniform
import ColdStartV13.V0808DirectT4OuterCoefficient

/-! Exact local moving-position derivative estimate, prior to any outer
sampling. F, H and Q all come from the original selected high law. -/
namespace ColdStartV13.V0808MixedT4SignedWindowPaid
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped MeasureTheory ContDiff ENNReal Gradient RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideHaar (face face_meas)
open ColdStartV13.V0808MixedT4WeightedQ (canonical)
open ColdStartV13.V0808MixedT4FixedNativeLaws (facePerm)
open ColdStartV13.V0808MixedT4RawScalarTape (High originalHigh lowerWindow scaled scaled_meas scaled_range exact_face split_meas highU)
open ColdStartV13.V0808MixedT4RawDeltaSquare (delta)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen native_contract)
open ColdStartV13.V0808MixedT4RawRetainedDelta (coeff coeff_read)
open ColdStartV13.V0808MixedT4NativeQ (selected retained_mass_bounds)
open ColdStartV13.V0808DirectT4ClockFaceBills (H Ew)
open ColdStartV13.V0808DirectT4ClockWindowH (eu)
open ColdStartV13.V0808DirectT4ClockDivergenceBorel (div cost)
open ColdStartV13.V0808DirectT4OuterCoefficient (hsBudget specBudget)
open ColdStartV13.V0808MixedT4SignedWindowAbsolute (rate)
open ColdStartV13.V0808MixedT4SignedReferenceCommute (upperReference)
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X

/-- The face and the retained-order high observations are only a
permutation, on exactly the full high law and chosen factor. -/
private theorem permutation (D : Inputs d) {E : D.Ambient≃D.Ambient} {v : ℝ} (rv : D.Factor E v) :
    MeasurePreserving (facePerm D) (originalHigh D rv) ((D.fullLaw E v).map (face D.spare)) := by
  refine ⟨(facePerm D).measurable,?_⟩
  have hSplit : (D.fullLaw E v).map (split D.spare)=originalHigh D rv := rv.fullSplit
  rw [←hSplit,Measure.map_map (facePerm D).measurable (split_meas D),exact_face D]
  rfl

private theorem read_delta (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (y : D.Ambient) :
    delta D E t ((face D.spare y).2.1,(face D.spare y).1)=delta D E t y :=
  coeff_read D ht E he y (fun _=>ContinuousLinearMap.id ℝ X)

set_option maxHeartbeats 900000 in
private theorem selected_apply_measurable (D : Inputs d) (hξ : 0<D.ξ)
    (hpaths : Function.Injective D.paths) (E : D.Ambient≃D.Ambient) {t a v : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (he : D.Chart t E) (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm)
    (ψ : ℝ→ℝ) (hψ : ∀ p,ψ p≤1)
    (u : D.Erased×S→X) (mu : Measurable u) :
    Measurable (fun q : D.Erased×S=>
      V0808DirectT4ClockSelectedBorel.T D E t a v ψ (q.1,q.2.2) q.2.1 (u q)) := by
  let Op := X→L[ℝ]X
  let : MeasurableSpace Op := borel Op
  let : BorelSpace Op := ⟨rfl⟩
  let r : D.Erased×S→(D.Erased×X)×X := fun q=>((q.1,q.2.2),q.2.1)
  have mr : Measurable r :=
    (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
  let T₀ : ((D.Erased×X)×X)→Op :=
    Function.uncurry (V0808DirectT4ClockSelectedBorel.T D E t a v ψ)
  have mT : Measurable T₀ :=
    (V0808DirectT4ClockSelectedBorel.actual D hξ hpaths E ht ha hv he hE hEi ψ hψ).1
  have mTr : Measurable (T₀ ∘ r) := mT.comp mr
  have hEval : Continuous (fun q : Op×X=>q.1 q.2) := continuous_fst.clm_apply continuous_snd
  exact hEval.measurable.comp (mTr.prodMk mu)

set_option maxHeartbeats 4300000 in
theorem actual :
    ∃ B : ℕ, ∀ {d : ℕ} (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ)
      (step time : ℕ) (g₁ g₂ : ℝ),
      let D := canonical C depth hist step time g₁ g₂
      ∀ {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (_ha : 10≤a) (_hav : a≤endPoint C.L)
        (_hv : v∈Icc (a+2) (a+3)) (E : D.Ambient≃D.Ambient) (_he : D.Chart t E)
        (rv : D.Factor E v),
      let Γ := D.fullLaw E v
      let F := ∫ y,‖delta D E t y‖^2 ∂Γ
      let Ew₀ := ∫ y,Ew D E ht v (face D.spare y) ∂Γ
      let Eu₀ := ∫ y,eu D rv t (face D.spare y) ∂Γ
      let H₀ := hsBudget v Ew₀ Eu₀
      let Q₀ := specBudget (B:ℝ) C.L v Eu₀
      Integrable (rate D E t) (lowerWindow a) ∧
        (∫ p,|rate D E t p| ∂lowerWindow a)≤(20/9:ℝ)*Real.sqrt F*
          (Real.sqrt (100*(H₀+Q₀))+Real.sqrt Q₀) := by
  obtain ⟨B,hQstock⟩ := V0808MixedT4NativeQUniform.actual
  refine ⟨B,?_⟩
  intro d C depth hist step time g₁ g₂ D t a v ht ha hav hv E he rv Γ F Ew₀ Eu₀ H₀ Q₀
  let Pos := Space d
  let P := D.Erased×(Pos×Pos)
  let Φ := face (d:=d) D.spare
  let μ := Γ.map Φ
  let F₁ := fun q : P=>delta D E t (q.2.1,q.1)
  let F₂ := fun q : P=>chosen D E (q.2.1,q.1) (F₁ q)
  let π := facePerm D
  have hπ : MeasurePreserving π (originalHigh D rv) μ := permutation D rv
  have mΦ : Measurable Φ := face_meas D.spare
  have hξ : 0<D.ξ := (V0808DirectFourthWidth.actual_inputs C).2.1
  have hpaths : Function.Injective D.paths := VisitTerminalAllLabels.paths_inj C.p (C.H-1)
  have hv₀ : 10≤v := by linarith only [ha,hv.1]
  obtain ⟨hE,hEi,_⟩ := V0808DirectT4ClockLowerRead.chart D.C ht D.root E he
  obtain ⟨s,ms,is,hs⟩ := V0808MixedT4SignedWindowRead.actual D hξ hpaths ht ha hv he hE hEi rv
  have hs₀ : s=ᵐ[lowerWindow a] rate D E t := (ae_restrict_mem measurableSet_Icc).mono hs
  obtain ⟨mδ,iδ⟩ := V0808MixedT4RawDeltaSquare.actual D hξ hpaths ht hv₀ E he rv
  have mF₁ : Measurable F₁ := mδ.measurable.comp (measurable_snd.fst.prodMk measurable_fst)
  have hδ : F₁ ∘ Φ=delta D E t := funext (read_delta D ht E he)
  have hI : Integrable (fun q=>‖F₁ q‖^2) μ :=
    (integrable_map_measure (mF₁.norm.pow_const 2).aestronglyMeasurable mΦ.aemeasurable).2
      (by change Integrable (fun y=>‖(F₁ ∘ Φ) y‖^2) Γ
          rw [hδ]
          exact iδ)
  have hF : MemLp F₁ 2 μ := (memLp_two_iff_integrable_sq_norm mF₁.aestronglyMeasurable).2 hI
  have hFmap : (∫ z,‖F₁ z‖^2 ∂μ)=F := by
    rw [integral_map mΦ.aemeasurable hI.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun y=>congrArg (fun x : Pos=>‖x‖^2) (congrFun hδ y))
  obtain ⟨mN,hN⟩ := native_contract D ht E he
  let Op := Pos→L[ℝ]Pos
  let : MeasurableSpace Op := borel Op
  let : BorelSpace Op := ⟨rfl⟩
  have cEval : Continuous (fun z : Op×Pos=>z.1 z.2) := continuous_fst.clm_apply continuous_snd
  have mEval : Measurable (fun z : Op×Pos=>z.1 z.2) := cEval.measurable
  let rN : P→Pos×D.Erased := fun q=>(q.2.1,q.1)
  have mrN : Measurable rN := measurable_snd.fst.prodMk measurable_fst
  have mNF : Measurable (fun q : P=>chosen D E (q.2.1,q.1)) := mN.measurable.comp mrN
  have mF₂ : Measurable F₂ := mEval.comp (mNF.prodMk mF₁)
  have hF₂le (q : P) : ‖F₂ q‖≤‖F₁ q‖ :=
    ((chosen D E (q.2.1,q.1)).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hN (q.2.1,q.1)))
  have iF₂ : Integrable (fun q=>‖F₂ q‖^2) μ := by
    refine hI.mono' (mF₂.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun q=>?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hF₂le q) 2
  have hF₂ : MemLp F₂ 2 μ := (memLp_two_iff_integrable_sq_norm mF₂.aestronglyMeasurable).2 iF₂
  have hF₂map : (∫ z,‖F₂ z‖^2 ∂μ)≤F :=
    (integral_mono iF₂ hI (fun z=>pow_le_pow_left₀ (norm_nonneg _) (hF₂le z) 2)).trans_eq hFmap
  have iW := (V0808DirectT4ClockFaceBills.Ew_integrable D hξ hpaths ht hv₀ E he hE hEi rv).2
  have hUp := V0808MixedT4UpperL2.actual D hξ hpaths ht hv₀ E he rv
  have iU : Integrable (eu D rv t) μ :=
    (memLp_two_iff_integrable_sq_norm hUp.2.aestronglyMeasurable).1 hUp.2
  have hWmap : (∫ z,Ew D E ht v z ∂μ)=Ew₀ := integral_map mΦ.aemeasurable iW.aestronglyMeasurable
  have hUmap : (∫ z,eu D rv t z ∂μ)=Eu₀ := integral_map mΦ.aemeasurable iU.aestronglyMeasurable
  refine V0808MixedT4SignedWindowAbsolute.from_upper_pairs C depth hist step time g₁ g₂ ht ha hv
    E he rv F H₀ Q₀ s ms is hs₀ ?_
  intro χ hχM hχ ψ
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  have mψ : Measurable ψ := scaled_meas D.retainedMass a χ hχM
  have nψ : ∀ p,0≤ψ p ∧ ψ p≤1 := scaled_range hc hc' ha χ hχ
  let Q := cost D E t a v ψ rv
  let A := div D E t a v ψ
  let P₁ := fun q : P=>H D E ht a v ψ q
  let V := fun q : P=>V0808DirectT4ClockSelectedBorel.T D E t a v ψ (q.1,q.2.2) q.2.1
    (D.highFaceMark t rv.fullDensity q)
  have mQ := (V0808DirectT4ClockDivergenceBorel.actual D hξ hpaths ht ha hv E he hE hEi rv ψ
    (fun p=>(nψ p).2)).2
  have hCarrier (y : D.Ambient) : peek D.spare ((0:Pos),(Φ y).1)=0 :=
    V0808DirectT4ClockLowerCarrierJets.clean_carrier D y.2
  have hQT (y : D.Ambient) :
      Q (Φ y)=‖selected D E t a v ψ (split D.spare y)‖^2*‖D.highFaceMark t rv.fullDensity (Φ y)‖^2 := by
    unfold Q cost eu
    rw [V0808DirectT4ClockSelectedBorel.at_carrier D E t a v ψ (Φ y).1 (hCarrier y) (Φ y).2.2]
    have hFace : Φ y=V0808MixedT4RawScalarTape.reassoc D (split D.spare y) :=
      congrFun (exact_face D) y
    rw [hFace]
    rfl
  obtain ⟨iQT,hQ⟩ := hQstock C depth hist step time g₁ g₂ ht ha hav hv E he rv ψ mψ nψ
  have iQ : Integrable Q μ :=
    (integrable_map_measure mQ.aestronglyMeasurable mΦ.aemeasurable).2
      (iQT.congr (ae_of_all _ fun y=>(hQT y).symm))
  have hQB : (∫ z,Q z ∂μ)≤Q₀ := by
    rw [integral_map mΦ.aemeasurable iQ.aestronglyMeasurable,integral_congr_ae (ae_of_all _ hQT)]
    exact hQ
  obtain ⟨iH,hHB⟩ := V0808DirectT4ClockWindowH.actual_face D hξ hpaths ht ha hv E he hE hEi rv ψ mψ nψ
  rw [hWmap,hUmap] at hHB
  obtain ⟨ma,ia,haB⟩ := V0808DirectT4ClockDivergenceGlobal.actual D hξ hpaths ht ha hv E he hE hEi rv ψ mψ nψ iQ
  have haC := haB.trans (mul_le_mul_of_nonneg_left (add_le_add hHB hQB) (by norm_num))
  have hM := VisitAdjointHilbertPair.inner_pair_of_adjoint_energy μ F₁ A (100*(H₀+Q₀))
    hF ma.aestronglyMeasurable ia haC
  have hVEq (z : High D) (hz : peek D.spare ((0:Pos),z.1.2)=0) :
      V (π z)=selected D E t a v ψ z (highU D t rv z) := by
    unfold V selected highU
    change V0808DirectT4ClockSelectedBorel.T D E t a v ψ (z.1.2,z.2) z.1.1
      (D.highFaceMark t rv.fullDensity (π z))=_
    rw [V0808DirectT4ClockSelectedBorel.at_carrier D E t a v ψ z.1.2 hz z.2]
    rfl
  have hVmeas : Measurable V :=
    selected_apply_measurable D hξ hpaths E ht ha hv he hE hEi ψ (fun p=>(nψ p).2)
      (D.highFaceMark t rv.fullDensity) hUp.1.measurable
  have hV₂ : Integrable (fun z=>‖V z‖^2) μ :=
    iQ.mono' (hVmeas.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z=>by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) ((V0808DirectT4ClockSelectedBorel.T D E t a v ψ
        (z.1,z.2.2) z.2.1).le_opNorm _) 2).trans_eq (by unfold Q cost eu; rw [mul_pow]))
  have hVB : (∫ z,‖V z‖^2 ∂μ)≤Q₀ :=
    (integral_mono hV₂ iQ (fun z=>by
      exact (pow_le_pow_left₀ (norm_nonneg _) ((V0808DirectT4ClockSelectedBorel.T D E t a v ψ
        (z.1,z.2.2) z.2.1).le_opNorm _) 2).trans_eq (by unfold Q cost eu; rw [mul_pow]))).trans hQB
  have hCorr := VisitAdjointHilbertPair.inner_pair_of_adjoint_energy μ F₂ V Q₀
    hF₂ hVmeas.aestronglyMeasurable hV₂ hVB
  have hErased : ∀ᵐ z ∂originalHigh D rv,peek D.spare ((0:Pos),z.1.2)=0 := by
    have hSplit : Γ.map (split D.spare)=originalHigh D rv := rv.fullSplit
    rw [←hSplit]
    exact V0808MixedT4SignedTapeL1.low_carrier D E v
  have hAdj_eq : (fun z : High D=>inner ℝ (F₁ (π z)) (A (π z)))=ᵐ[originalHigh D rv]
      upperReference D E t a v ψ := by
    filter_upwards [hErased] with z hz
    have hAt := V0808DirectT4ClockDivergenceBorel.at_carrier D E t a v ψ z.1.2 hz (z.1.1,z.2)
    change inner ℝ (F₁ (π z)) (div D E t a v ψ (z.1.2,(z.1.1,z.2)))=_
    rw [hAt]
    rfl
  have hCorr_eq : (fun z : High D=>inner ℝ (F₂ (π z)) (V (π z)))=ᵐ[originalHigh D rv]
      fun z=>inner ℝ (coeff D E t (chosen D E) z.1) (selected D E t a v ψ z (highU D t rv z)) := by
    filter_upwards [hErased] with z hz
    rw [hVEq z hz]
    rfl
  constructor
  · rw [←integral_congr_ae hAdj_eq, hπ.integral_comp' (fun z=>inner ℝ (F₁ z) (A z)),←hFmap]
    exact hM.2
  · rw [←integral_congr_ae hCorr_eq,hπ.integral_comp' (fun z=>inner ℝ (F₂ z) (V z))]
    exact hCorr.2.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hF₂map) (Real.sqrt_nonneg _))

end
end ColdStartV13.V0808MixedT4SignedWindowPaid
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedWindowPaid.actual
