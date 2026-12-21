import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalHighL2
import ColdStartV13.V0808GainChronologicalMultiplierContract
import ColdStartV13.VisitGeneralObservedSide

/-! Same-side assembly for the two actual chronological angular marks.
The upper source and both conditional expectations are taken at the
very same physical precision and the lower clock is the exact native
one. No signed/window bound, fictitious projection, or independent
high L² premise is an input. -/
namespace ColdStartV13.V0808GainChronologicalSideFrames
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (body)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitTerminalAllNodeFiniteJets (FiniteJet)
open ColdStartV13.VisitNativeTraceRead (peek atom Slots pack_fill)
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.V0808GainNativeSplitOrigin.Split (contraction lawSource lawSource_prob)
open ColdStartV13.V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open ColdStartV13.V0808GainConditionalHaar.SideFibres
  (retainedSwap retainedSwap_prob sideSpareKernel sideSpareKernel_markov)
open ColdStartV13.V0808GainSameLawObservation (observeKernel observeKernel_markov)
open ColdStartV13.VisitPhysicalSourceKernels (sourceSpareKernel sourceSpareKernel_markov sourceSparePrior)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ColdStartV13.ComparisonPhysicalDraws (frozenImpulse readBlock)
open ColdStartV13.ComparisonMomentStep (beforeNoiseLaw)
open ColdStartV13.V0808CanonicalOldLikelihood (canonical)
open ColdStartV13.V0808PaidGainHessian (prior)
open ColdStartV13.V0808InitialSideFrame (gain)
open ColdStartV13.V0808GainUpperSideThinLog (sidePotential conditionalLog)
open ColdStartV13.V0808GainConditionalHaar.NativeConditional (sideTotal)
open ColdStartV13.V0808GainUpperSideThinMap (fibreMap)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitGeneralSideFrame (Frame Regular)
open ColdStartV13.VisitGeneralActualEasyRead (ProjectedMark)
open ColdStartV13.V0808GainChronologicalMixedMarks
  (affineOne affineTwo offsetOne offsetTwo direction firstMark secondMark)
open ColdStartV13.V0808GainChronologicalMarkRegularity (MarkJets)
open ColdStartV13.VisitHardPolynomialInputs (C1Poly)
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius bounds)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.V0808GainNativeHighCostSplit (fixedMultiplier)
open ColdStartV13.VisitNativeAugmentedTest (intoN)
open ColdStartV13.V0808GainChronologicalMultiplierCap (Contract)
open scoped ENNReal ContDiff MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1700000
variable {d h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "N" C:max => physicalCount (Data.p C) h+size (Data.p C) h
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "S" C:max => State d (M (Data.p C) h)

def testedVector (C : Data d) (u : Fin (Total C.p (h+1))→ℝ) : Fin (M C.p h)→ℝ :=
  Fin.snoc (fun i : Fin (N C)=>u (body (p:=C.p) (h:=h) i)) 0

def radial (C : Data d) :=
  scale (d:=d) (physicalRadius C.q (p:=C.p) (h:=h)) (fun i=>(bounds C.frame i).1.ne')

private theorem idPoly : C1Poly (fun _ : X=>ContinuousLinearMap.id ℝ X) := by
  refine ⟨contDiff_const,⟨1,zero_le_one,0,fun _=>?_⟩,⟨1,zero_le_one,0,fun _=>?_⟩⟩
  · simpa only [pow_zero,mul_one] using (norm_id_le : ‖ContinuousLinearMap.id ℝ X‖≤1)
  · simp only [fderiv_fun_const,Pi.zero_apply,norm_zero,pow_zero,mul_one,zero_le_one]

theorem withLowerReads (C : Data d) (H : C.H=h+1) (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction C.p C.H) (u : Fin (Total C.p (h+1))→ℝ) {s r a v : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hr : 0<r) (hr₁ : r≤1)
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (D : A C→L[ℝ]X) (hD : ∀x,D (atom (Fin.last (N C)) x).2=0)
    {m : ℕ} (book : Slots (M C.p h) m) (hbook : book.rows.Nodup) (hoff : Fin.last (N C)∉book.rows)
    (e : Tape X m≃Tape X m) (he : ContDiff ℝ 3 e) (hei : ContDiff ℝ 3 e.symm) :
    let E := chart book hbook e
    let sr := radial (h:=h) C
    let η' := testedVector C u
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ history (step+1)
    let ζ₀ := (H ▸ ζ : Reduction C.p (h+1))
    let η := physicalCoeffs ζ₀ s
    let c := ∑i,(η i)^2
    let ρ := Λ.map Prod.swap
    let M₀ := lawSource id η E ρ (stdGaussian (A C))
    let j := Fin.last (N C)
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ
    let R := retainedSwap M₀.fst
    let F₁ := fun y p z=>let q := max 10 p
      firstMark (prior C) (r^2) D E (k q) (column ζ₀ s q) (direction ζ₀ u s q) q (fibreMap j y z)
    let F₂ := fun y p z=>let q := max 10 p
      secondMark (prior C) (r^2) D E sr.symm.toContinuousLinearMap (k q) (column ζ₀ s q) (fibreMap j y z)
    (∀y,(E y).1=y.1) → Priced E → Priced E.symm →
    (∀i,FiniteJet i (E : S C→S C) ∧ FiniteJet i (E.symm : S C→S C)) →
    Contract C E → (∑i,(η' i)^2≤4) →
    ∃ f : S C→ℝ, ∃ (hQ : IsMarkovKernel (canonicalSpare j f)),
      letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
      letI : IsProbabilityMeasure ρ :=
        (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
      letI : IsProbabilityMeasure M₀ :=
        lawSource_prob id measurable_id η E
          (VisitTraceExtension.parallelChart_jets book.pack book.fill (pack_fill book hbook) e he hei).1.continuous
          ρ (stdGaussian (A C))
      letI : IsProbabilityMeasure R := retainedSwap_prob M₀.fst
      letI := hQ
      let O := sourceSpareKernel M₀.condKernel (fun _=>c) (contraction η ∘ E.symm) v
      (∀ᵐ y ∂M₀.fst,canonicalSpare j f y=
        sourceSparePrior M₀.condKernel (fun _=>c) (contraction η ∘ E.symm) y) ∧
      ∀ᵐ y ∂R.fst,
        let ν := R.condKernel y
        let J := sidePotential (prior C) (r^2) D y
        let J₂ := (V0808GainSideAnalytic.reference C hr hr₁ D y).1.of_le (by norm_num : (2:ℕ∞ω)≤4)
        let Q₁ := V0808GainSameSideRegular.frame c v j y f ν J J₂ (fun _=>ContinuousLinearMap.id ℝ X) (F₁ y v) (F₁ y)
        let N₂ := intoN (fixedMultiplier E sr.toContinuousLinearMap y η')
        let Q₂ := V0808GainSameSideRegular.frame c v j y f ν J J₂ N₂ (F₂ y v) (F₂ y)
        let K := (sideSpareKernel O).comap (Prod.mk y) measurable_prodMk_left
        Q₁.μ=(R.condKernel y ⊗ₘ K) ∧ Q₂.μ=Q₁.μ ∧
          Regular Q₁ a v (1/8) (1/2) ∧ Regular Q₂ a v (1/8) (1/2) ∧
          readBlock j y=0 ∧ ∀p≥10,
            let U := V0808GainChronologicalRegularLog.logAt c f j y J p
            V0808GainChronologicalRegularLog.PointJets J U ∧
              (∀z : Y,VisitPositionMixedScore.momScore U z=
                (VisitSparePhysical.precisionGain p*column ζ₀ s p j) •
                  observedMark (k p) p (column ζ₀ s p) E (fibreMap j y z)) ∧
              U=conditionalLog (prior C) (r^2) D j y
                (VisitChartContinuity.obs E (VisitAmbientGainPDE.raw (k p) (column ζ₀ s p)))
                (sideTotal j y
                  (VisitChartContinuity.obs E (VisitAmbientGainPDE.raw (k p) (column ζ₀ s p)))) := by
  intro E sr η' ξ Λ ζ₀ η c ρ M₀ j ℓ P k R F₁ F₂ hX hPF hPI hJet hNC hMass
  have hξ : 0<ξ := by
    change 0<(1/32:ℝ)*Real.sqrt (Precision.m C.A C.k C.κ)
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (Precision.m_pos (by have := C.k16; omega)
      (zero_le_one.trans C.hk)))
  have haV : a+1<v := by linarith [hv.1]
  have hv₀ : 10≤v := by linarith [hv.1]
  have hmax : max 10 v=v := max_eq_right hv₀
  have hjets := VisitTraceExtension.parallelChart_jets book.pack book.fill (pack_fill book hbook) e he hei
  obtain ⟨hSp,hShift⟩ := V0808GainNativeSpareShift.chart_spare book hbook e j hoff
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure M₀ := lawSource_prob id measurable_id η E hjets.1.continuous ρ _
  let : IsProbabilityMeasure R := retainedSwap_prob M₀.fst
  obtain ⟨hc,hc₁,f,_hUnit,hF,hQ,hPrior,hMarg,hLog⟩ :=
    V0808GainChronologicalRegularLog.nativeWithReadback (v:=v) C H history step ζ hs hr hr₁ ha E
      hjets.1 hjets.2 hPF hPI hJet hSp hShift D hD
  let : IsMarkovKernel (canonicalSpare j f) := hQ
  refine ⟨f,hQ,hPrior,?_⟩
  let O := sourceSpareKernel M₀.condKernel (fun _=>c) (contraction η ∘ E.symm) v
  have hMeas : Measurable (contraction η ∘ E.symm) :=
    (contraction η).continuous.measurable.comp hjets.2.continuous.measurable
  let : IsMarkovKernel O := sourceSpareKernel_markov M₀.condKernel measurable_const hMeas v
  let : IsMarkovKernel (sideSpareKernel O) := sideSpareKernel_markov O
  have hSame := V0808GainChronologicalRegularTransport.high M₀.fst M₀.condKernel
    (canonicalSpare j f) c v (by linarith) hv₀ (contraction η ∘ E.symm) hMeas hPrior
  have hSupport := V0808GainChronologicalHighL2.supported η E hjets.1.continuous hSp ρ
    (stdGaussian (A C))
  have hBase := V0808GainNativeWindowProjection.actual C.frame h hξ history step (prior C)
    C.p1 ζ H hs book hbook hoff e he hei ha haV
  filter_upwards [hSame,hSupport,hMarg,hBase] with y hyK hy₀ hyν hyZ
  let ν := R.condKernel y
  let K := (sideSpareKernel O).comap (Prod.mk y) measurable_prodMk_left
  let Q := (canonicalSpare j f).comap (fun x : X=>(x,y)) (measurable_id.prodMk measurable_const)
  let Qhi := observeKernel Q (gain c v)
  let : IsMarkovKernel Qhi := observeKernel_markov Q _
  let J := sidePotential (prior C) (r^2) D y
  let Z := fun p z=>observedMark (k p) p (column ζ₀ s p) E (fibreMap j y z)
  let I := sr.symm.toContinuousLinearMap
  let η₀ := Fin.snoc (α:=fun _ : Fin (N C+1)=>ℝ) η 0
  let N₂ := intoN (fixedMultiplier E sr.toContinuousLinearMap y η')
  have hEq : ν ⊗ₘ K=ν ⊗ₘ Qhi := Measure.compProd_congr hyK
  obtain ⟨hU,hW⟩ := hLog y hy₀
  have hJ := V0808GainSideAnalytic.reference C hr hr₁ D y
  have hMom := V0808GainChronologicalHighL2.moment j y ν f hF hyν J hJ.1.continuous
    hc hc₁ hv₀ (hU v hv₀).1
  have hProj : ProjectedMark ν K a (ouPrecisionClock c v) (Z v) (fun p=>Z (max 10 p)) :=
    ⟨hyZ.1,hyZ.2.1,by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with p hp
      exact ae_of_all _ (hyZ.2.2.2.2.1 p hp),hyZ.2.2.2.2.2⟩
  obtain ⟨hF₁,hF₂⟩ := V0808GainChronologicalMarkRegularity.actual C H history step hξ
    ζ u hs hr hr₁ ha haV.le E hjets.1 hjets.2 (fun i=>(hJet i).1) (fun i=>(hJet i).2)
    hPF hPI D I hX hD hSp hShift y hyZ.2.2.1
  have hL₁ := V0808GainChronologicalHighL2.marks _ hMom (v:=v) (F₁ y) hF₁
  have hL₂ := V0808GainChronologicalHighL2.marks _ hMom (v:=v) (F₂ y) hF₂
  have hL₁' : MemLp (F₁ y v) 2 (ν ⊗ₘ K) := by rw [hEq]; exact hL₁
  have hL₂' : MemLp (F₂ y v) 2 (ν ⊗ₘ K) := by rw [hEq]; exact hL₂
  have hK₀ := (V0808CanonicalOldLikelihood.actual C.frame h hξ history step).2
  obtain ⟨hA₁,hA₂,hN₂⟩ := V0808GainChronologicalMatrixJets.actual E
    (fun i=>(hJet i).1) (fun i=>(hJet i).2) sr.toContinuousLinearMap I η₀ η' y
  obtain ⟨hB₁,_⟩ := V0808GainChronologicalMatrixJets.offset_actual C hr hr₁ E
    (fun i=>(hJet i).1) (fun i=>(hJet i).2) hPF hPI D I η' y
  have hB₂ := (V0808GainChronologicalMatrixJets.offset_actual C hr hr₁ E
    (fun i=>(hJet i).1) (fun i=>(hJet i).2) hPF hPI D I η₀ y).2
  obtain ⟨⟨B₁,hB₁'⟩,⟨B₂,hB₂'⟩⟩ := V0808GainChronologicalMatrixJets.coefficient_bounds E
    (hJet 1).1 (hJet 1).2 I η₀ η'
  have hPoint (z : Y) :
      V0808GainChronologicalMixedMarks.fullPoint (Fin.last (N C)) y z = fibreMap j y z := by
    change ((z.1,y) : S C)+atom j z.2 = (z.1,y)+atom j z.2
    rfl
  have hPmarks := V0808GainChronologicalMixedMarks.projected (prior C) (sq_pos_of_pos hr)
    D I E hjets.1 hjets.2 hX hD hSp hShift ζ₀ u s k (fun p hp=>(hK₀ p hp).1)
    (fun p hp=>(hK₀ p hp).2.1) y ν K a v hv₀ _ hProj hA₁.1.continuous hA₂.1.continuous
    hB₁.1.continuous hB₂.1.continuous ⟨B₁,fun x=>hB₁' (x,y)⟩ ⟨B₂,fun x=>hB₂' (x,y)⟩
    (by simpa only [F₁,hmax,hPoint] using hL₁') (by simpa only [F₂,hmax,hPoint] using hL₂')
  have hP₁ := V0808GainChronologicalRegularTransport.projected ν K Qhi hyK ha hv₀
    (F₁ y v) (F₁ y) (by simpa only [F₁,hmax,hPoint] using hPmarks.1)
  have hP₂ := V0808GainChronologicalRegularTransport.projected ν K Qhi hyK ha hv₀
    (F₂ y v) (F₂ y) (by simpa only [F₂,hmax,hPoint] using hPmarks.2)
  refine ⟨hEq.symm,rfl,?_,?_,hy₀,hU⟩
  · exact V0808GainChronologicalRegularLog.regular C hr hr₁ hc hc₁ ha hv D j y f hF ν hyν
      (fun _=>ContinuousLinearMap.id ℝ X) contDiff_const idPoly (fun _=>norm_id_le)
      (F₁ y v) (F₁ y) hF₁.1 hF₁.2.1 hF₁.2.2.1 hF₁.2.2.2
      (fun p hp=>(hU p hp).1) hW hP₁
  · exact V0808GainChronologicalRegularLog.regular C hr hr₁ hc hc₁ ha hv D j y f hF ν hyν
      N₂ hN₂.1 hN₂.2 (hNC y η' hMass) (F₂ y v) (F₂ y)
      hF₂.1 hF₂.2.1 hF₂.2.2.1 hF₂.2.2.2 (fun p hp=>(hU p hp).1) hW hP₂


theorem actual (C : Data d) (H : C.H=h+1) (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction C.p C.H) (u : Fin (Total C.p (h+1))→ℝ) {s r a v : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hr : 0<r) (hr₁ : r≤1)
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (D : A C→L[ℝ]X) (hD : ∀x,D (atom (Fin.last (N C)) x).2=0)
    {m : ℕ} (book : Slots (M C.p h) m) (hbook : book.rows.Nodup) (hoff : Fin.last (N C)∉book.rows)
    (e : Tape X m≃Tape X m) (he : ContDiff ℝ 3 e) (hei : ContDiff ℝ 3 e.symm) :
    let E := chart book hbook e
    let sr := radial (h:=h) C
    let η' := testedVector C u
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ history (step+1)
    let ζ₀ := (H ▸ ζ : Reduction C.p (h+1))
    let η := physicalCoeffs ζ₀ s
    let c := ∑i,(η i)^2
    let ρ := Λ.map Prod.swap
    let M₀ := lawSource id η E ρ (stdGaussian (A C))
    let j := Fin.last (N C)
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ
    let R := retainedSwap M₀.fst
    let F₁ := fun y p z=>let q := max 10 p
      firstMark (prior C) (r^2) D E (k q) (column ζ₀ s q) (direction ζ₀ u s q) q (fibreMap j y z)
    let F₂ := fun y p z=>let q := max 10 p
      secondMark (prior C) (r^2) D E sr.symm.toContinuousLinearMap (k q) (column ζ₀ s q) (fibreMap j y z)
    (∀y,(E y).1=y.1) → Priced E → Priced E.symm →
    (∀i,FiniteJet i (E : S C→S C) ∧ FiniteJet i (E.symm : S C→S C)) →
    Contract C E → (∑i,(η' i)^2≤4) →
    ∃ f : S C→ℝ, ∃ (hQ : IsMarkovKernel (canonicalSpare j f)),
      letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
      letI : IsProbabilityMeasure ρ :=
        (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
      letI : IsProbabilityMeasure M₀ :=
        lawSource_prob id measurable_id η E
          (VisitTraceExtension.parallelChart_jets book.pack book.fill (pack_fill book hbook) e he hei).1.continuous
          ρ (stdGaussian (A C))
      letI : IsProbabilityMeasure R := retainedSwap_prob M₀.fst
      letI := hQ
      let O := sourceSpareKernel M₀.condKernel (fun _=>c) (contraction η ∘ E.symm) v
      ∀ᵐ y ∂R.fst,
        let ν := R.condKernel y
        let J := sidePotential (prior C) (r^2) D y
        let J₂ := (V0808GainSideAnalytic.reference C hr hr₁ D y).1.of_le (by norm_num : (2:ℕ∞ω)≤4)
        let Q₁ := V0808GainSameSideRegular.frame c v j y f ν J J₂ (fun _=>ContinuousLinearMap.id ℝ X) (F₁ y v) (F₁ y)
        let N₂ := intoN (fixedMultiplier E sr.toContinuousLinearMap y η')
        let Q₂ := V0808GainSameSideRegular.frame c v j y f ν J J₂ N₂ (F₂ y v) (F₂ y)
        let K := (sideSpareKernel O).comap (Prod.mk y) measurable_prodMk_left
        Q₁.μ=(R.condKernel y ⊗ₘ K) ∧ Q₂.μ=Q₁.μ ∧
          Regular Q₁ a v (1/8) (1/2) ∧ Regular Q₂ a v (1/8) (1/2) := by
  intro E sr η' ξ Λ ζ₀ η c ρ M₀ j ℓ P k R F₁ F₂ hX hPF hPI hJet hNC hMass
  obtain ⟨f,hQ,_,hReg⟩ :=
    withLowerReads C H history step ζ u hs hr hr₁ ha hv D hD book hbook hoff e he hei
      hX hPF hPI hJet hNC hMass
  exact ⟨f,hQ,hReg.mono (fun _ hy=>⟨hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.1⟩)⟩

end
end ColdStartV13.V0808GainChronologicalSideFrames
#assert_standard_axioms ColdStartV13.V0808GainChronologicalSideFrames.withLowerReads
#assert_standard_axioms ColdStartV13.V0808GainChronologicalSideFrames.actual
