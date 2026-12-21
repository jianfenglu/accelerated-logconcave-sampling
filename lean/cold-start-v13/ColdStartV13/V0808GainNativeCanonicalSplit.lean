import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainNativeHaarOrigin
import ColdStartV13.V0808GainPhysicalSplit

/-! Original scheduled compact phase, literal native physical split and
Haar-normalized prior, on one E and the same actual length s for all
finite momenta. This discharges the same-law witness hNative, not the
signed error price or the conditional spatial jet assembly. -/
namespace ColdStartV13.V0808GainNativeCanonicalSplit
open Set Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal ContDiff MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitPhysicalSourceKernels (sourceSparePrior)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitCoefficientPhysicalPath (mass retained_mass)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonMomentStep (beforeNoiseLaw)
open ColdStartV13.ComparisonPhysicalDraws (frozenImpulse)
open ColdStartV13.V0808CanonicalOldLikelihood (canonical)
open ColdStartV13.V0808GainNativeSplitOrigin (unitRaw)
open ColdStartV13.V0808GainNativeSplitOrigin.Split (lawSource lawSource_prob contraction)
open ColdStartV13.V0808GainPhysicalSplitMap (split filled)
open ColdStartV13.V0808GainPhysicalSplitHaar (retainedBase spareDensity)
open ColdStartV13.V0808GainSameLawFibre (fibre)
open ColdStartV13.V0808GainSameLawObservation (observeKernel)
noncomputable section
set_option maxHeartbeats 1200000
variable {d grid rows H h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "N" => (VisitActualTraceSlots.physicalCount grid h+VisitStackAuxiliaryFullLabels.size grid h)
local notation "A" => ArraySpace (N+1) d
local notation "S" => State d (N+1)

theorem actual (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) (hg : 1≤grid)
    (ζ : Reduction grid H) (hH : H=h+1) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hPF : Priced E) (hPI : Priced E.symm)
    (hRead : ∀y,peek (Fin.last N) (E y)=peek (Fin.last N) y)
    (hShift : ∀y u,E (y+atom (Fin.last N) u)=E y+atom (Fin.last N) u) :
    let Λ := phaseLaw F depth ξ history (step+1)
    let η := physicalCoeffs (hH ▸ ζ : Reduction grid (h+1)) s
    let c := ∑i,(η i)^2
    let ρ := Λ.map Prod.swap
    let M := lawSource id η E ρ (stdGaussian A)
    let j := Fin.last N
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw F depth ξ history step) (baseLaw rows (depth+1) d) ℓ
      (frozenImpulse F depth (history step).1 (history step).2)
    let f := fun p : ℝ=>obs E (raw (canonical P ℓ ξ p)
      (column (hH ▸ ζ : Reduction grid (h+1)) s p))
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (step+1)).1
    letI : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    letI : IsProbabilityMeasure M := lawSource_prob id measurable_id η E hE.continuous ρ (stdGaussian A)
    0≤c ∧ c≤1/128 ∧
    ∃ f₁ : S→ℝ, (unitRaw ρ η).map E=densityLaw (vol d (N+1)) f₁ ∧
      ContDiff ℝ 2 f₁ ∧ TameRatio f₁ 1 ∧
      let Q := fibre volume (fun z : S×X=>ENNReal.ofReal (f₁ (filled j z)))
      IsMarkovKernel Q ∧
      M.fst=(retainedBase j).withDensity (V0808GainSameLawFibre.mass volume (spareDensity j f₁)) ∧
      (∀ᵐ a ∂M.fst,Q a=sourceSparePrior M.condKernel (fun _=>c) (contraction η ∘ E.symm) a) ∧
      ∀p≥10, observed Λ ζ s p hH E=densityLaw (vol d (N+1)) (f p) ∧
        ContDiff ℝ 2 (f p) ∧ TameRatio (f p) 1 ∧
        (densityLaw (vol d (N+1)) (f p)).map (split j)=
          M.fst ⊗ₘ observeKernel Q (absoluteGain c p) := by
  intro Λ η c ρ M j ℓ P f
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (step+1)).1
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure M := lawSource_prob id measurable_id η E hE.continuous ρ (stdGaussian A)
  have hc₀ : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hc : c≤1/128 := by
    change mass (physicalCoeffs _ s)≤1/128
    rw [physical_mass]
    exact (retained_mass hg _ s).trans (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  obtain ⟨f₁,hUnitHaar,hF₁,hT₁⟩ := V0808GainNativeHaarOrigin.unit F depth hξ history step η
    (hc.trans (by norm_num)) E hE hI hPF hPI
  have hT₁' := hT₁
  obtain ⟨_,C₁,A₁,b₁,_,_,hC₁,hA₁,hb₁,_,_,hUp₁,hLow₁,_⟩ := hT₁'
  have hPos₁ (y : S) : 0<f₁ y := (mul_pos hA₁ (Real.exp_pos _)).trans_le (hLow₁ y)
  obtain ⟨hU,hV⟩ := V0808GainNativeSplitOrigin.selected Λ hg ζ hH hs E hE.continuous hI.continuous hRead hShift
  have hSplit : split (d:=d) j=V0808GainNativeSplitOrigin.Split.split j := rfl
  have hUnit : (densityLaw (vol d (N+1)) f₁).map (split j)=
      M.fst ⊗ₘ sourceSparePrior M.condKernel (fun _=>c) (contraction η ∘ E.symm) := by
    rw [←hUnitHaar,hSplit]
    exact hU
  let G := fun p : ℝ=>(observed Λ ζ s p hH E).map (split j)
  obtain ⟨hMark,hν,hQ,hNative⟩ := V0808GainPhysicalSplit.actual M.fst M.condKernel
    (show c<1 by linarith) (contraction η ∘ E.symm)
    ((contraction η).continuous.measurable.comp hI.continuous.measurable)
    j f₁ hF₁.continuous.measurable hPos₁ hC₁ hb₁ hUp₁ G hUnit
    (fun p hp=>by change (observed Λ ζ s p hH E).map (split j)=_; rw [hSplit]; exact hV p hp)
  refine ⟨hc₀,hc,f₁,hUnitHaar,hF₁,hT₁,hMark,hν,hQ,fun p hp=>?_⟩
  obtain ⟨he,hFp,hTp⟩ := V0808GainNativeHaarOrigin.finite F depth hξ history step hg ζ hH hs hp E hE hI hPF hPI
  refine ⟨he,hFp,hTp,?_⟩
  rw [←he]
  exact hNative p hp

end
end ColdStartV13.V0808GainNativeCanonicalSplit
#assert_standard_axioms ColdStartV13.V0808GainNativeCanonicalSplit.actual
#print axioms ColdStartV13.V0808GainNativeCanonicalSplit.actual
