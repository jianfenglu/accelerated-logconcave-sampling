import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitCoefficientFreshRefresh
import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw

/-! Refresh only the actually absent compact W/G entries. The full old
phase remains fixed, and the original selected E is applied afterwards.
In particular the chronological prefix is not refitted or resampled. -/
namespace ColdStartV13.V0808GainChronologicalFreshLaw
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitNativeTraceRead (Slots peek)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitCoefficientFreshRefresh (refresh refresh_read refresh_other refresh_score expectation)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (normalized_lift)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed compact_integral)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass observed_full)
open ColdStartV13.VisitCoefficientPhysicalPath (mass full fixed_norm retained_mass)
open ColdStartV13.VisitSparePhysical (precisionGain)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped BigOperators ENNReal
noncomputable section

variable {d h p m n : ℕ}
local notation "X" => Space d
local notation "A" m:max => ArraySpace m d
local notation "S" m:max => State d m

theorem refresh_measurable (j : Fin m) :
    Measurable (fun z : A m×X=>refresh j z.2 z.1) := by
  unfold refresh VisitRankOneGaussian.replaceProjection
  fun_prop

/-- An earlier chronological prefix is exactly unchanged by refreshing
an absent later label. Merely preserving its affine centre would not
identify the chart or its fitted readout. -/
theorem pack_refresh (r : Slots m n) (j : Fin m) (hj : j∉r.rows) (x w : X) (y : A m) :
    r.pack (x,refresh j w y)=r.pack (x,y) := by
  induction r with
  | root i =>
    have hi : i≠j := fun h=>hj (by simp [Slots.rows,h])
    change (x,readBlock i (refresh j w y))=(x,readBlock i y)
    rw [refresh_other j i hi w y]
  | next r i k ih =>
    have hi : i≠j := fun h=>hj (by simp [Slots.rows,h])
    have hk : k≠j := fun h=>hj (by simp [Slots.rows,h])
    have hr : j∉r.rows := fun h=>hj (by simp [Slots.rows,h])
    change (r.pack (x,refresh j w y),readBlock i (refresh j w y),readBlock k (refresh j w y))=
      (r.pack (x,y),readBlock i y,readBlock k y)
    rw [ih hr,refresh_other j i hi w y,refresh_other j k hk w y]

/-- The actual old OU raw momentum read is fixed under the same
refreshes, before the chosen chart is applied. -/
theorem likelihood_read_refresh (b : Fin m→ℝ) (j : Fin m) (hj : b j=0)
    (w : X) (y : A m) :
    (lift b).adjoint (refresh j w y)=(lift b).adjoint y := by
  let c := fun k=>(1:ℝ)*b k
  have hc : c j=0 := by simp [c,hj]
  calc
    _ = normalizedRead 1 c (refresh j w y) := (normalized_lift (by norm_num) b _).symm
    _ = normalizedRead 1 c y := refresh_score j hc 1 w y
    _ = _ := normalized_lift (by norm_num) b y

theorem compact_refresh (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (hg : 1≤p) (ζ : Reduction p (h+1)) {s q : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q)
    (E : S (M p h)→S (M p h)) (hE : Measurable E)
    (i j : Fin (M p h)) (hi : column ζ s q i=0) (hj : column ζ s q j=0)
    (G : S (M p h)→ℝ≥0∞) (hG : Measurable G) :
    let β := precisionGain q
    let b := column ζ s q
    (∫⁻ z,G z ∂observed Λ ζ s q rfl E)=
      ∫⁻ x,∫⁻ y,∫⁻ w,∫⁻ g,G (E (x,refresh j g (refresh i w y)))
        ∂stdGaussian X ∂stdGaussian X
        ∂(sourceRetainedJoint (Λ.condKernel x) (lift b) β).fst ∂Λ.fst := by
  intro β b
  let c := fun k=>β*b k
  have hβ : 0<β := (precisionGain_bounds hq).1
  have hβs : β^2<1 := by
    change (Real.sqrt (q/(1+q)))^2<1
    rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith)),div_lt_one (by linarith)]
    linarith
  have hSmall : mass (physicalCoeffs ζ s)≤1/128 := by
    rw [physical_mass]
    apply (retained_mass hg ζ s).trans
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2]
  have hCol : c=full β (physicalCoeffs ζ s) :=
    observed_full _ (hSmall.trans_lt (by norm_num)) hβ
  have hMass : (∑ k,c k^2)=β^2 := by
    rw [hCol]
    exact fixed_norm β _ (hSmall.trans
      ((by norm_num : (1:ℝ)/128≤10/11).trans (precisionGain_bounds hq).2.1))
  have hc : axis (d:=d) β c=lift b := by
    unfold axis
    congr 1
    funext k
    exact mul_div_cancel_left₀ _ hβ.ne'
  have hci : c i=0 := by simp [c,b,hi]
  have hcj : c j=0 := by simp [c,b,hj]
  rw [compact_integral Λ hg ζ hs hq rfl E hE G hG]
  apply lintegral_congr
  intro x
  let μ := Λ.condKernel x
  let F : A (M p h)→ℝ≥0∞ := fun y=>G (E (x,y))
  let J : A (M p h)→ℝ≥0∞ := fun y=>∫⁻ g,F (refresh j g y) ∂stdGaussian X
  have hF : Measurable F := hG.comp (hE.comp (measurable_const.prodMk measurable_id))
  have hJ : Measurable J := (hF.comp (refresh_measurable j)).lintegral_prod_right'
  have hFresh := (expectation μ hβ hβs c hMass j hcj F hF).trans
    (expectation μ hβ hβs c hMass i hci J hJ)
  rw [hc] at hFresh
  exact hFresh

end
end ColdStartV13.V0808GainChronologicalFreshLaw
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFreshLaw.pack_refresh
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFreshLaw.likelihood_read_refresh
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFreshLaw.compact_refresh
#print axioms ColdStartV13.V0808GainChronologicalFreshLaw.compact_refresh
