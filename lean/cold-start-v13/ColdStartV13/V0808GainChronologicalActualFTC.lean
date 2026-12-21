import ColdStartV13.V0808GainChronologicalMeanRateBorel
import ColdStartV13.V0808GainChronologicalLengthFTC
import ColdStartV13.V0808GainChronologicalUniformFTC
import ColdStartV13.V0808GainNormalizedAngularMarks
import ColdStartV13.V0808GainStarZeroRootRead
import ColdStartV13.VisitStackOriginalWeightedScore
import ColdStartV13.StandardAxiomAudit

/-! Use the very same chronological chart in the two original FTCs.
The Borel rate is cut only outside the physical clock and precision
region; the endpoints remain the native signed score pairings. -/
namespace ColdStartV13.V0808GainChronologicalActualFTC
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitJointPhaseWhite (Joint)
open VisitNativeTraceRead (atom peek)
open VisitStackPriceCalculus (Priced)
open VisitStackThirdCalculus (PricedThird)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitSparePhysical (precisionGain)
open VisitStackOriginalWeightedScore (dx)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitNativeTranslatedReference (ref)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open V0808GainChronologicalReceiver (angleLaw)
open V0808GainChronologicalMeanRateBorel (lengthDomain)
open V0808StarCompactGainRateBorel (mean mean_meas mean_eq domain)
open V0808StarCompactGainInputs (allowed allowed_eq)
open V0808GainStarZeroRootRead (zeroScale)
open V0808UniformGainColumn (scaledReduction)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonMomentStep (beforeNoiseLaw)
open ComparisonPhysicalDraws (frozenImpulse)
open scoped RealInnerProductSpace Interval
open private match_length from ColdStartV13.V0808GainChronologicalMeanRateBorel
open private raw_normalized from ColdStartV13.V0808GainNormalizedAngularMarks

noncomputable section
variable {d p h : ℕ}
local notation "X" => Space d
local notation "S" => State d (M p h)
local notation "A" => ArraySpace (M p h) d
local notation "U" => ℝ×ℝ
local notation "W" => ℝ×(ℝ×ℝ)
local notation "I" => Icc (0:ℝ) (1/16)
local notation "J" => Fin.last (physicalCount p h+size p h)

def pair (ζ : Reduction p (h+1)) (E : S≃S) (k : ℝ→Joint X→ℝ)
    (P : Measure X) (r : ℝ) (D : A→L[ℝ]X) (z : U) : ℝ :=
  mean ζ E k P r D (1,z)

def zeroPair (ζ : Reduction p (h+1)) (E : S≃S) (k : ℝ→Joint X→ℝ)
    (P : Measure X) (r : ℝ) (D : A→L[ℝ]X) (z : U) : ℝ :=
  mean ζ E k P r D (0,z)

def lengthRate (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction p (h+1)) (E : S≃S) (k : ℝ→Joint X→ℝ)
    (P : Measure X) (r : ℝ) (D : A→L[ℝ]X) : U→ℝ :=
  lengthDomain.indicator (fun z : U=>∫y,
    V0808GainChronologicalLengthRate.fullRate ζ z.2 z.1 E (k z.2) P r D y
      ∂observed Λ ζ z.1 z.2 rfl E)

def angleRate (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction p (h+1)) (E : S≃S) (k : ℝ→Joint X→ℝ)
    (P : Measure X) (r : ℝ) (D : A→L[ℝ]X) : W→ℝ :=
  domain.indicator (fun z : W=>∫y,
    V0808GainChronologicalUniformRate.fullRate ζ z.2.1 z.2.2 z.1 E (k z.2.2) P r D y
      ∂observed Λ (scaledReduction ζ (allowed z.1)) z.2.1 z.2.2 rfl E)

def nativePair (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction p (h+1)) (E : S≃S) (k : ℝ→Joint X→ℝ)
    (P : Measure X) (r : ℝ) (D : A→L[ℝ]X) (s v : ℝ) : ℝ :=
  let b := column ζ s v
  let L := fun y=>Real.log (obs E (raw (k v) b) y/ref P r D y)
  MeasureTheory.integral (observed Λ ζ s v rfl E)
    (fun y => inner ℝ (dx (fderiv ℝ L y)) (observedMark (k v) v b E y))

theorem length_on (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction p (h+1)) (E : S≃S) (k : ℝ→Joint X→ℝ)
    (P : Measure X) (r : ℝ) (D : A→L[ℝ]X) {s v : ℝ}
    (hs : s∈Ioo (0:ℝ) (1/16)) (hv : 10≤v) :
    lengthRate Λ ζ E k P r D (s,v)=∫y,V0808GainChronologicalLengthRate.fullRate ζ v s E (k v) P r D y
      ∂observed Λ ζ s v rfl E :=
  indicator_of_mem (show (s,v)∈lengthDomain from ⟨hs,hv⟩) _

theorem angle_on (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction p (h+1)) (E : S≃S) (k : ℝ→Joint X→ℝ)
    (P : Measure X) (r : ℝ) (D : A→L[ℝ]X) {s v θ : ℝ}
    (hs : s∈I) (hv : 10≤v) (ht : θ∈Ioo (0:ℝ) 1) :
    angleRate Λ ζ E k P r D (θ,(s,v))=
      ∫y,V0808GainChronologicalUniformRate.fullRate ζ s v θ E (k v) P r D y
        ∂observed Λ (scaledReduction ζ (allowed θ)) s v rfl E :=
  indicator_of_mem (show (θ,(s,v))∈domain from ⟨ht,hs,hv⟩) _

private theorem norm_pos {v : ℝ} (hv : 10≤v) : precisionGain v≠0 :=
  (Real.sqrt_pos.mpr (div_pos (by linarith : 0<v) (by linarith : 0<1+v))).ne'

set_option maxHeartbeats 1800000 in
theorem actual (C : Data d) {ξ : ℝ} (hξ : 0<ξ) (hist : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction C.p (h+1)) {r : ℝ} (hr : 0<r)
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : PricedThird E) (hEI : Priced E.symm)
    (hI : ContDiff ℝ 3 E.symm) (hX : ∀y,(E y).1=y.1)
    (hS : ∀y,peek (Fin.last (physicalCount C.p h+size C.p h)) (E y)=
      peek (Fin.last (physicalCount C.p h+size C.p h)) y)
    (hShift : ∀y z,E (y+atom (Fin.last (physicalCount C.p h+size C.p h)) z)=
      E y+atom (Fin.last (physicalCount C.p h+size C.p h)) z)
    (D : ArraySpace (M C.p h) d→L[ℝ]X)
    (hD : ∀z,D (atom (Fin.last (physicalCount C.p h+size C.p h)) z).2=0) :
    let Λ := phaseLaw C.frame h ξ hist (step+1)
    letI := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
    let ℓ := length (hist step).1 (hist step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ hist step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (hist step).1 (hist step).2)
    let k := V0808CanonicalOldLikelihood.canonical P ℓ ξ
    let μ := V0808PaidGainHessian.prior C
    let F := pair ζ E k μ r D
    let F₀ := zeroPair ζ E k μ r D
    let Aₛ := lengthRate Λ ζ E k μ r D
    let Aθ := angleRate Λ ζ E k μ r D
    Measurable F ∧ Measurable F₀ ∧ Measurable Aₛ ∧ Measurable Aθ ∧
    (∀s∈I,∀v≥10,
      IntervalIntegrable (fun u=>Aₛ (u,v)) volume 0 s ∧
        F (s,v)-F (0,v)=∫u in (0:ℝ)..s,Aₛ (u,v)) ∧
    (∀s∈I,∀v≥10,F (s,v)-F₀ (s,v)=∫θ,Aθ (θ,(s,v)) ∂angleLaw) ∧
    (∀s∈I,∀v≥10,F (s,v)=nativePair Λ ζ E k μ r D s v ∧
      F₀ (s,v)=nativePair Λ (scaledReduction ζ zeroScale) E k μ r D s v) := by
  intro Λ ℓ P k μ F F₀ Aₛ Aθ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
  let : IsProbabilityMeasure μ := V0808PaidGainHessian.prior_probability C
  obtain ⟨mk,hk⟩ := V0808CanonicalOldLikelihood.actual C.frame h hξ hist step
  have m := mean_meas ζ E hE.smooth hI k mk (fun v hv=>⟨(hk v hv).1,(hk v hv).2.1⟩) μ hr D
  have hMean {s v θ : ℝ} (hs : s∈I) (hv : 10≤v) (ht : θ∈Icc (0:ℝ) 1) :=
    mean_eq Λ C.p1 ζ hs hv ht E hE.smooth hI hS hShift k
      (hk v hv).1 (hk v hv).2.1 (hk v hv).2.2 μ hr D hD
  have hF {s v : ℝ} (hs : s∈I) (hv : 10≤v) :
      F (s,v)=V0808GainChronologicalLengthRate.expected Λ ζ v E (k v) μ r D s :=
    (hMean hs hv (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)).trans
      (match_length Λ ζ s v E (k v) μ r D)
  obtain ⟨mAθ,mAₛ⟩ := V0808GainChronologicalMeanRateBorel.actual C hξ hist step ζ hr E
    hE hEI hI hX hS hShift D hD
  refine ⟨m.comp (measurable_const.prodMk measurable_id),m.comp (measurable_const.prodMk measurable_id),
    mAₛ,mAθ,?_,?_,?_⟩
  · intro s hs v hv
    let R := fun u=>∫y,V0808GainChronologicalLengthRate.fullRate ζ v u E (k v) μ r D y
      ∂observed Λ ζ u v rfl E
    obtain ⟨hI₀,hFTC⟩ := (V0808GainChronologicalLengthFTC.actual C hξ hist step ζ hv hr E
      hE hEI hI hX hS hShift D hD).2 s hs
    have he : EqOn (fun u=>Aₛ (u,v)) R (Ioo (0:ℝ) s) :=
      fun u hu=>length_on Λ ζ E k μ r D ⟨hu.1,hu.2.trans_le hs.2⟩ hv
    refine ⟨?_,?_⟩
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1] at hI₀ ⊢
      exact (integrableOn_congr_fun he measurableSet_Ioo).mpr hI₀
    · rw [hF hs hv,hF (by constructor <;> norm_num : (0:ℝ)∈I) hv,hFTC]
      rw [intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_of_le hs.1,
        integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
      exact (setIntegral_congr_fun measurableSet_Ioo he).symm
  · intro s hs v hv
    let R := fun θ=>∫y,V0808GainChronologicalUniformRate.fullRate ζ s v θ E (k v) μ r D y
      ∂observed Λ (scaledReduction ζ (allowed θ)) s v rfl E
    obtain ⟨_,_,he⟩ := V0808GainChronologicalUniformFTC.actual C hξ hist step ζ hs hv hr E
      hE hEI hI hX hS hShift D hD
    change mean ζ E k μ r D (1,(s,v))-mean ζ E k μ r D (0,(s,v))=_
    rw [hMean hs hv (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩),
      hMean hs hv (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩),he]
    change (∫θ in Icc (0:ℝ) 1,R θ)=(∫θ in Icc (0:ℝ) 1,Aθ (θ,(s,v)))
    rw [integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo]
    exact (setIntegral_congr_fun measurableSet_Ioo (fun θ hθ=>angle_on Λ ζ E k μ r D hs hv hθ)).symm
  · intro s hs v hv
    have hCol : V0808GainNativeTangents.compactPath (h:=h) v
        (VisitCoefficientPhysicalPath.retained C.p (h+1) ζ) s=column ζ s v :=
      (V0808GainNativeTangents.physical C.p1 ζ hs hv).2.1
    have hzero : allowed 0=zeroScale :=
      Subtype.ext (allowed_eq (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩))
    have hCol₀ : V0808GainNativeTangents.compactPath (h:=h) v
        (V0808UniformGainColumn.uniformRetained ζ s) 0=column (scaledReduction ζ zeroScale) s v :=
      (V0808GainNativeTangents.auxiliary C.p1 ζ hs hv zeroScale).2.1
    have hz (b : Fin (M C.p h)→ℝ) (y : State d (M C.p h)) :
        (precisionGain v)⁻¹ • VisitActualAngularMixed.Z (k v) b E y=observedMark (k v) v b E y := by
      rw [raw_normalized (k v) b E y v (norm_pos hv),smul_smul,inv_mul_cancel₀ (norm_pos hv),one_smul]
    constructor
    · rw [hF hs hv]
      simp only [V0808GainChronologicalLengthRate.expected,nativePair,hCol,hz,
        V0808GainStarPreshearPayoff.pos,dx]
    · change mean ζ E k μ r D (0,(s,v))=_
      rw [hMean hs hv (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)]
      simp only [V0808StarCompactGainDerivative.expected,nativePair,hCol₀,hzero,hz,
        V0808GainStarPreshearPayoff.pos,dx]

end
end ColdStartV13.V0808GainChronologicalActualFTC
#assert_standard_axioms ColdStartV13.V0808GainChronologicalActualFTC.actual
