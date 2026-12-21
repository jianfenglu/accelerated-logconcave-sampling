import ColdStartV13.V0808MixedT4SignedTapeBounds
import ColdStartV13.V0808MixedT4SignedWindowGlue
import ColdStartV13.V0808MixedT4RawUpperMoment
import ColdStartV13.PolynomialMoment

/-! True joint L¹ of both original lower derivative/reference terms on
the kept-array × high spare × new Gaussian tape. Thus the global signed
IPP is not relying on a formal Fubini exchange of a totalized integral. -/
namespace ColdStartV13.V0808MixedT4SignedTapeL1
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space lift)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ExponentialSquareMoment (HasMoment map_of_linear_growth)
open ColdStartV13.ComparisonMomentStep (prod_hasMoment std_hasMoment)
open ColdStartV13.VisitPositionClockMarker (lowerMomentum)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideAE (split spare eraseArray)
open ColdStartV13.V0808InitialHeldSideHaar (face face_meas)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (carrier)
open ColdStartV13.V0808MixedT4PhysicalLower (K retained)
open ColdStartV13.V0808MixedT4RawScalarTape (High lowerWindow originalHigh originalTape exact_face split_meas)
open ColdStartV13.V0808MixedT4SignedGlobalFubini (lowerDerivative lowerReference referenceTape)
open ColdStartV13.V0808MixedT4SignedActualRead (tapeRead preservation keeps)
open ColdStartV13.V0808MixedT4SignedTapeBorel (TapeArg diffCore refCore cores agreement probe probe_measurable)
open ColdStartV13.V0808MixedT4SignedTapeBounds (Bound radius)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X

theorem original_moment (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {E : D.Ambient≃D.Ambient} {t v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hv : 10≤v)
    (he : D.Chart t E) (rv : D.Factor E v) :
    HasMoment ((originalHigh D rv).prod (stdGaussian X)) := by
  let : IsProbabilityMeasure (retained D E) := rv.retainedProb
  let : IsMarkovKernel (K D rv) := rv.unitSpareMarkov
  let : IsProbabilityMeasure (originalHigh D rv) := by unfold originalHigh; infer_instance
  let A := D.Erased
  let R : A→L[ℝ]X := readBlock D.spare
  let L : X→L[ℝ]A := lift (basis D.spare)
  let S₀ := snd ℝ X A
  let T : D.Ambient→L[ℝ]High D := ((fst ℝ X A).prod
    (((ContinuousLinearMap.id ℝ A)-L.comp R).comp S₀)).prod (R.comp S₀)
  have hT : split D.spare=⇑T := rfl
  have hΓ := V0808MixedT4RawUpperMoment.law_hasMoment D hξ hpaths ht hv E he
  have hSplit : (D.fullLaw E v).map (split D.spare)=originalHigh D rv := rv.fullSplit
  have hG : HasMoment (originalHigh D rv) := by
    rw [←hSplit,hT]
    apply map_of_linear_growth T.measurable hΓ (C:=‖T‖)
    intro y
    exact (T.le_opNorm y).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg T))
  exact prod_hasMoment hG std_hasMoment

theorem low_carrier (D : Inputs d) (E : D.Ambient≃D.Ambient) (p : ℝ) :
    ∀ᵐ z ∂(D.fullLaw E p).map (split D.spare),peek D.spare ((0:X),z.1.2)=0 := by
  let μ := D.fullLaw E p
  let r : High D→D.Erased := fun q=>q.1.2
  have hr : Measurable r := measurable_fst.snd
  have hM : (μ.map (split D.spare)).map r=μ.map (fun y=>(face D.spare y).1) := by
    rw [Measure.map_map hr (split_meas D),exact_face D]
    rfl
  have hFace : ∀ᵐ b ∂(μ.map (split D.spare)).map r,peek D.spare ((0:X),b)=0 := by
    rw [hM]
    exact carrier D.spare μ
  exact ae_of_ae_map hr.aemeasurable hFace

private theorem high_carrier (D : Inputs d) {E : D.Ambient≃D.Ambient} {v : ℝ}
    (rv : D.Factor E v) : ∀ᵐ z ∂originalHigh D rv,peek D.spare ((0:X),z.1.2)=0 := by
  have hSplit : (D.fullLaw E v).map (split D.spare)=originalHigh D rv := rv.fullSplit
  rw [←hSplit]
  exact low_carrier D E v

private theorem probe_radius (D : Inputs d) {a v : ℝ} (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (p : ℝ) (hp : p∈Icc a (a+1)) (z : High D×X) :
    radius D (probe D v (p,z))≤2*(1+‖z‖)^2 := by
  obtain ⟨hc,hc'⟩ := V0808MixedT4NativeQ.retained_mass_bounds D
  let c := D.retainedMass
  let o := lowerMomentum c v p z.1.2 z.2
  have hs : 0≤VisitMomentumClock.ouPrecisionClock c v p :=
    (VisitShiftedDerivativeBudget.shifted_ou_time_and_noise hc hc' ha hp hv).1.le
  have ho : ‖o‖≤‖z.1.2‖+‖z.2‖ := VisitOUPositionPolynomial.observedPair_norm_le hs z.1.2 z.2
  have hb : ‖z.1.1.2‖≤‖z‖ := (norm_snd_le z.1.1).trans ((norm_fst_le z.1).trans (norm_fst_le z))
  have hx : ‖z.1.1.1‖≤‖z‖ := (norm_fst_le z.1.1).trans ((norm_fst_le z.1).trans (norm_fst_le z))
  have hOld : ‖z.1.2‖≤‖z‖ := (norm_snd_le z.1).trans (norm_fst_le z)
  have hFresh : ‖z.2‖≤‖z‖ := norm_snd_le z
  have hZ : ‖(z.1.1.1,o)‖≤2*‖z‖ := by
    rw [Prod.norm_def,max_le_iff]
    constructor <;> linarith only [hx,hOld,hFresh,ho,norm_nonneg z]
  change (1+‖z.1.1.2‖)*(1+‖(z.1.1.1,o)‖)≤_
  have hB₁ : 1+‖z.1.1.2‖≤1+‖z‖ := add_le_add le_rfl hb
  have hZ₁ : 1+‖(z.1.1.1,o)‖≤1+2*‖z‖ := add_le_add le_rfl hZ
  refine (mul_le_mul hB₁ hZ₁ (by positivity) (by positivity)).trans ?_
  nlinarith only [norm_nonneg z]

private theorem on_tape (D : Inputs d) {E : D.Ambient≃D.Ambient} {a v : ℝ}
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (rv : D.Factor E v)
    (hMom : HasMoment ((originalHigh D rv).prod (stdGaussian X)))
    (g : TapeArg D→ℝ) (hg : Measurable g) (hB : Bound D g) :
    Integrable (g ∘ probe D v) (originalTape D a rv) := by
  let μ := originalHigh D rv
  let γ := stdGaussian X
  let ρ := lowerWindow a
  let : IsProbabilityMeasure (retained D E) := rv.retainedProb
  let : IsMarkovKernel (K D rv) := rv.unitSpareMarkov
  let : IsProbabilityMeasure μ := by unfold μ originalHigh; infer_instance
  let : IsFiniteMeasure ρ := by unfold ρ lowerWindow; infer_instance
  obtain ⟨B,hB,n,h⟩ := hB
  let G : High D×X→ℝ := fun z=>(B*2^n)*(1+‖z‖)^(2*n)
  have hG : Integrable G (μ.prod γ) := by
    refine PolynomialMoment.integrable_of_growth hMom
      (by fun_prop : Continuous G).aestronglyMeasurable (C:=B*2^n) (2*n) ?_
    refine ae_of_all _ (fun z=>?_ )
    have hG₀ : 0≤G z := by dsimp only [G]; positivity
    exact (Real.norm_of_nonneg hG₀).le
  have hCar : ∀ᵐ z ∂μ,peek D.spare ((0:X),z.1.2)=0 := high_carrier D rv
  have hc₁ := (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=γ)).ae hCar
  have hc₂ := (Measure.quasiMeasurePreserving_snd (μ:=ρ) (ν:=μ.prod γ)).ae hc₁
  have hp₀ : ∀ᵐ p ∂ρ,p∈Icc a (a+1) := ae_restrict_mem measurableSet_Icc
  have hp₁ := (Measure.quasiMeasurePreserving_fst (μ:=ρ) (ν:=μ.prod γ)).ae hp₀
  refine (hG.comp_snd ρ).mono' (hg.comp (probe_measurable D v)).aestronglyMeasurable ?_
  filter_upwards [hc₂,hp₁] with q hb hp
  have hi := h (probe D v q) (ha.trans hp.1) hb
  have hR := probe_radius D ha hv q.1 hp q.2
  change ‖g (probe D v q)‖≤G q.2
  refine hi.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold radius; positivity) hR _) hB).trans_eq ?_)
  simp only [G,mul_pow,pow_mul,mul_assoc]

/-- Unweighted exact raw products are jointly L¹. The weighted reference
receipt follows from the same law and multiplication by a Borel bounded
precision weight. -/
theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {E : D.Ambient≃D.Ambient} {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v)
    (ψ : ℝ→ℝ) (hm : Measurable ψ) (hn : ∀ p,0≤ψ p ∧ ψ p≤1) :
    (∀ᵐ p ∂lowerWindow a,
      Integrable (lowerDerivative D E t p) ((D.fullLaw E p).map (split D.spare)) ∧
      Integrable (lowerReference D E t p) ((D.fullLaw E p).map (split D.spare))) ∧
    Integrable (referenceTape D E t v ψ) (originalTape D a rv) := by
  let μ := originalHigh D rv
  let γ := stdGaussian X
  let ρ := lowerWindow a
  let F := fun q : ℝ×(High D×X)=>lowerDerivative D E t q.1 (tapeRead D q.1 v q.2)
  let G := fun q : ℝ×(High D×X)=>lowerReference D E t q.1 (tapeRead D q.1 v q.2)
  let : IsProbabilityMeasure (retained D E) := rv.retainedProb
  let : IsMarkovKernel (K D rv) := rv.unitSpareMarkov
  let : IsProbabilityMeasure μ := by unfold μ originalHigh; infer_instance
  let : IsFiniteMeasure ρ := by unfold ρ lowerWindow; infer_instance
  have hv₀ : 10≤v := by linarith only [ha,hv.1]
  have hMom := original_moment D hξ hpaths ht hv₀ he rv
  obtain ⟨hMD,hMR⟩ := cores D hξ hpaths ht he hE hEi
  obtain ⟨hBD,hBR⟩ := V0808MixedT4SignedTapeBounds.actual D hξ hpaths ht he
  have hD := on_tape D ha hv rv hMom _ hMD hBD
  have hR := on_tape D ha hv rv hMom _ hMR hBR
  have hCar : ∀ᵐ z ∂μ,peek D.spare ((0:X),z.1.2)=0 := high_carrier D rv
  have hc₁ := (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=γ)).ae hCar
  have hc₂ := (Measure.quasiMeasurePreserving_snd (μ:=ρ) (ν:=μ.prod γ)).ae hc₁
  have hSame : ∀ᵐ q ∂ρ.prod (μ.prod γ), diffCore D E t (probe D v q)=F q ∧
      refCore D E t (probe D v q)=G q := by
    filter_upwards [hc₂] with q hb
    rcases q with ⟨p,⟨⟨⟨x,b⟩,o⟩,g⟩⟩
    exact agreement D hξ hpaths ht he b hb x (lowerMomentum D.retainedMass v p o g)
  have hDI : Integrable F (originalTape D a rv) := hD.congr (hSame.mono fun q h=>h.1)
  have hRI : Integrable G (originalTape D a rv) := hR.congr (hSame.mono fun q h=>h.2)
  constructor
  · have hWin : ∀ᵐ p ∂ρ,p∈Icc a (a+1) := ae_restrict_mem measurableSet_Icc
    filter_upwards [hWin,hDI.prod_right_ae,hRI.prod_right_ae] with p hp hD' hR'
    have hp₀ : 10≤p := ha.trans hp.1
    have hpv : p<v := by linarith only [hp.2,hv.1]
    obtain ⟨rp,_⟩ := V0808MixedT4NativeLowerSections.pinned_factor D hξ hpaths ht hp₀ E he hE hEi
    have hPres := preservation D hξ hpaths ht hp₀ hpv he rp rv
    let f := fun z : High D=>((p,z.1.2),(z.1.1,z.2))
    have hf : Measurable f := (measurable_const.prodMk measurable_fst.snd).prodMk
      (measurable_fst.fst.prodMk measurable_snd)
    have hEq : ∀ᵐ z ∂(D.fullLaw E p).map (split D.spare),
        diffCore D E t (f z)=lowerDerivative D E t p z ∧
        refCore D E t (f z)=lowerReference D E t p z :=
      (low_carrier D E p).mono fun z hz=>agreement D hξ hpaths ht he z.1.2 hz z.1.1 z.2
    have hMD' := ((hMD.comp hf).aestronglyMeasurable).congr (hEq.mono fun _ h=>h.1)
    have hMR' := ((hMR.comp hf).aestronglyMeasurable).congr (hEq.mono fun _ h=>h.2)
    rw [←hPres.map_eq] at hMD' hMR' ⊢
    exact ⟨(integrable_map_measure hMD' hPres.measurable.aemeasurable).2 hD',
      (integrable_map_measure hMR' hPres.measurable.aemeasurable).2 hR'⟩
  · exact hRI.norm.mono' ((hm.comp measurable_fst).aestronglyMeasurable.mul hRI.aestronglyMeasurable)
      (ae_of_all _ fun q=>by
        change ‖ψ q.1*G q‖≤‖G q‖
        rw [norm_mul,Real.norm_of_nonneg (hn q.1).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hn q.1).2)

end
end ColdStartV13.V0808MixedT4SignedTapeL1
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedTapeL1.original_moment
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedTapeL1.actual
