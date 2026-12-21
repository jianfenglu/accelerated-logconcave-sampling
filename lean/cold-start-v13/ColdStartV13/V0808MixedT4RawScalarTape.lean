import ColdStartV13.V0808MixedT4RawMatrixTape
import ColdStartV13.V0808MixedT4RawPairCore
import ColdStartV13.V0808MixedT4LowerRowLaw
import ColdStartV13.VisitSparePrecisionSpeed

/-! Absolute integrability before any signed exchange, on the actual
original high branch and the unchanged fresh lower-OU noise tape.
The exact physical representative is used; the caller supplies the
original retained coefficient's square, not a new law. -/
namespace ColdStartV13.V0808MixedT4RawScalarTape
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped MeasureTheory RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitSparePrecisionSpeed (spareVariance spare_variance_bounds)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideHaar (face literal_face)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe)
open ColdStartV13.V0808MixedT4PhysicalLower (K retained)
open ColdStartV13.V0808MixedT4RawMatrixTape (tapeBlock tapeBlock_stronglyMeasurable)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
abbrev Ret (D : Inputs d) := X×D.Erased
abbrev High (D : Inputs d) := Ret D×X
abbrev Arg (D : Inputs d) := ℝ×(High D×X)

def reassoc (D : Inputs d) (q : High D) : D.Erased×(X×X) :=
  (q.1.2,(q.1.1,q.2))

theorem reassoc_measurable (D : Inputs d) : Measurable (reassoc D) :=
  measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)

theorem exact_face (D : Inputs d) : face D.spare=reassoc D ∘ split D.spare :=
  funext (literal_face D.spare)

def lowerWindow (a : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).restrict (Icc a (a+1))

def originalHigh (D : Inputs d) {E : D.Ambient≃D.Ambient} {v : ℝ} (rv : D.Factor E v) :
    Measure (High D) := retained D E ⊗ₘ observe (K D rv) (absoluteGain D.retainedMass v)

def originalTape (D : Inputs d) {E : D.Ambient≃D.Ambient} {v : ℝ} (a : ℝ) (rv : D.Factor E v) :
    Measure (Arg D) := (lowerWindow a).prod ((originalHigh D rv).prod (stdGaussian X))

def highU (D : Inputs d) {E : D.Ambient≃D.Ambient} {v : ℝ}
    (t : ℝ) (rv : D.Factor E v) : High D→X :=
  D.highFaceMark t rv.fullDensity ∘ reassoc D

def scaled (c a : ℝ) (χ : ℝ→ℝ) (p : ℝ) : ℝ :=
  if p∈Icc a (a+1) then (9/10:ℝ)*χ p/spareVariance c p else 0

theorem scaled_meas (c a : ℝ) (χ : ℝ→ℝ) (hχ : Measurable χ) : Measurable (scaled c a χ) := by
  have hV : Measurable (spareVariance c) := by
    unfold spareVariance
    exact (measurable_id.div (measurable_const.add measurable_id)).sub_const c
  unfold scaled
  exact Measurable.ite measurableSet_Icc ((hχ.const_mul (9/10:ℝ)).div hV) measurable_const

theorem scaled_range {c a : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a)
    (χ : ℝ→ℝ) (hχ : ∀ p,0≤χ p ∧ χ p≤1) (p : ℝ) :
    0≤scaled c a χ p ∧ scaled c a χ p≤1 := by
  unfold scaled
  split_ifs with hp
  · have hs := (spare_variance_bounds hc hc' (ha.trans hp.1)).1
    have hPos : 0<spareVariance c p := (by norm_num : (0:ℝ)<9/10).trans_le hs
    refine ⟨div_nonneg (mul_nonneg (by norm_num) (hχ p).1) hPos.le,?_⟩
    apply (div_le_iff₀ hPos).2
    rw [one_mul]
    exact (mul_le_of_le_one_right (by norm_num) (hχ p).2).trans hs
  · exact ⟨le_rfl,zero_le_one⟩

theorem split_meas (D : Inputs d) : Measurable (split (d:=d) D.spare) := by
  unfold split V0808InitialHeldSideAE.eraseArray V0808InitialHeldSideAE.spare
  fun_prop

theorem transfer_face (D : Inputs d) {E : D.Ambient≃D.Ambient} {v : ℝ}
    (rv : D.Factor E v) (f : D.Erased×(X×X)→ℝ) (hf : Measurable f)
    (h : Integrable (f ∘ face D.spare) (D.fullLaw E v)) :
    Integrable (f ∘ reassoc D) (originalHigh D rv) := by
  have hs : (D.fullLaw E v).map (split D.spare)=originalHigh D rv := rv.fullSplit
  have he : (f ∘ reassoc D) ∘ split D.spare=f ∘ face D.spare := by
    funext y
    exact congrArg f (congrFun (exact_face D) y).symm
  rw [←hs]
  exact (integrable_map_measure (hf.comp (reassoc_measurable D)).aestronglyMeasurable
    ((split_meas D).aemeasurable)).2 (he.symm ▸ h)

def payoff (D : Inputs d) {E : D.Ambient≃D.Ambient} {v : ℝ} (t : ℝ) (rv : D.Factor E v)
    (A : Ret D→X) (b : ℝ→ℝ) (q : Arg D) : ℝ :=
  b q.1 * inner ℝ (A q.2.1.1) (tapeBlock (K D rv) D.retainedMass v q (highU D t rv q.2.1))

theorem on_split (D : Inputs d) {E : D.Ambient≃D.Ambient} {t a v : ℝ}
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (rv : D.Factor E v)
    (hc : 0≤D.retainedMass) (hc' : D.retainedMass≤1/128)
    (A : Ret D→X) (mA : Measurable A) (mU : Measurable (highU D t rv))
    (hA : Integrable (fun z : High D=>‖A z.1‖^2) (originalHigh D rv))
    (hU : Integrable (fun z=>‖highU D t rv z‖^4) (originalHigh D rv))
    (b : ℝ→ℝ) (mb : Measurable b) (hb : ∀ p,|b p|≤1) :
    Integrable (payoff D t rv A b) (originalTape D a rv) := by
  let Op := X→L[ℝ]X
  let : MeasurableSpace Op := borel Op
  let : BorelSpace Op := ⟨rfl⟩
  let ρ := lowerWindow a
  let μ := originalHigh D rv
  let γ := stdGaussian X
  let : IsFiniteMeasure ρ := by unfold ρ lowerWindow; infer_instance
  let τ := retained D E
  let κ := K D rv
  let : IsProbabilityMeasure τ := rv.retainedProb
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  let : IsProbabilityMeasure (originalHigh D rv) := by
    change IsProbabilityMeasure (τ ⊗ₘ observe κ (absoluteGain D.retainedMass v))
    infer_instance
  let S : Arg D→Op := tapeBlock κ D.retainedMass v
  let a₀ : Arg D→X := fun q=>A q.2.1.1
  let u₀ : Arg D→X := fun q=>highU D t rv q.2.1
  let w : Arg D→ℝ := fun q=>b q.1
  have hAm : Measurable a₀ := mA.comp measurable_snd.fst.fst
  have hUm : Measurable u₀ := mU.comp measurable_snd.fst
  have hSm : Measurable S := (tapeBlock_stronglyMeasurable κ D.retainedMass v).measurable
  have hAp : Continuous (fun z : Op×X=>z.1 z.2) := continuous_fst.clm_apply continuous_snd
  have hInner : Continuous (fun z : X×X=>inner ℝ z.1 z.2) := continuous_inner
  have hPair : Measurable (fun q : Arg D=>w q*inner ℝ (a₀ q) (S q (u₀ q))) :=
    (mb.comp measurable_fst).mul (hInner.measurable.comp
      (hAm.prodMk (hAp.measurable.comp (hSm.prodMk hUm))))
  have hAA : Integrable (fun q : Arg D=>‖a₀ q‖^2) (ρ.prod (μ.prod γ)) :=
    (hA.comp_fst γ).comp_snd ρ
  have hUU : Integrable (fun q : Arg D=>‖u₀ q‖^4) (ρ.prod (μ.prod γ)) :=
    (hU.comp_fst γ).comp_snd ρ
  have hSS : Integrable (fun q : Arg D=>‖S q‖^4) (ρ.prod (μ.prod γ)) :=
    V0808MixedT4RawMatrixTape.joint τ κ hc hc' ha hv
  exact V0808MixedT4RawPairCore.weighted (ρ.prod (μ.prod γ)) a₀ u₀ S w
    hPair.aestronglyMeasurable (ae_of_all _ (fun q=>hb q.1)) hAA hSS hUU

end
end ColdStartV13.V0808MixedT4RawScalarTape
#assert_standard_axioms ColdStartV13.V0808MixedT4RawScalarTape.scaled_range
#assert_standard_axioms ColdStartV13.V0808MixedT4RawScalarTape.transfer_face
#assert_standard_axioms ColdStartV13.V0808MixedT4RawScalarTape.on_split
