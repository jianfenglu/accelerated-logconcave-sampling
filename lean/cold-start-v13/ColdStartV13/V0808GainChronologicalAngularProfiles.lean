import ColdStartV13.V0808GainChronologicalCurvatureField
import ColdStartV13.V0808GainChronologicalColumnBorel
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalRateGeometry
import ColdStartV13.V0808GainChronologicalLeadingProduct
import ColdStartV13.VisitPathLengthFTC
import ColdStartV13.V0808GainAllPathReceiver
import ColdStartV13.V0806NativeFixedLengthDensity

/-! The actual unweighted and length-weighted curvature profiles are
Borel jointly in angle. The proof uses the variable retained column
and exact native density, not measurability of a selected chart
varying with angle: the chart is fixed once by its original row. -/
namespace ColdStartV13.V0808GainChronologicalAngularProfiles
open Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackAuxiliaryFixedLengthColumn (column)
open V0808GainChronologicalFullRateSplit (curvature curvature_measurable)
open V0808GainChronologicalRatePaid (Geometry uniformCurvatureCap geometry_cast_scale geometry_uniform_at)
open V0808GainChronologicalReceiver (angleLaw angleProfile)
open V0808GainAllPathReceiver (weightedProfile)
open V0808GainChronologicalCurvature (scalePath finite_curvature)
open V0808GainMaximumReadback (Path Kpath rowZ)
open V0808GainAllChartBook (height)
open V0808StarCompactGainInputs (allowed allowed_eq)
open V0808UniformGainColumn (scaledReduction uniformRetained uniformDirection)
open V0808GainB2SelectedAv (oldLikelihood)
open V0808GainNativeTangents (compactPath)
open VisitTerminalCharts (clip clip_mem clip_meas)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open RelativeDeBruijn (densityLaw)
open VisitLengthDensity (law hi)
open OuterTableColumns (bracketMeasure)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open V0106PrefixReceiver (Hist n theta)
open private weightedProfile_le from ColdStartV13.V0808GainAllPathReceiver
open scoped ContDiff ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) (Data.H C-1))
local notation "U" => ℝ×(ℝ×ℝ)
local notation "T2" => ℝ×ℝ

theorem actual (C : Data d) (r : Path C) (hist : Hist) (step : ℕ)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (E : S C≃S C) (c : Fin (M C.p (n C))→ℝ) (g : Geometry C r E c) :
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
      Measurable (angleProfile C (step+1) Λ r) ∧ Measurable (weightedProfile C (step+1) Λ r) ∧
      Integrable (angleProfile C (step+1) Λ r) angleLaw ∧
      Integrable (weightedProfile C (step+1) Λ r) angleLaw := by
  intro Λ hKL
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let h := n C
  let ζ := (height C ▸ r.red : Reduction C.p (h+1))
  let ζ' := fun q : U=>scaledReduction r.red (allowed q.1)
  let D := (lift (d:=d) c).adjoint
  let k := oldLikelihood C h (theta C) hist step
  let s := fun q : U=>clip (1/16) q.2.1
  let v := fun q : U=>max 10 q.2.2
  let t := fun q : U=>(allowed q.1 : ℝ)
  let b := fun q : U=>column (height C ▸ ζ' q : Reduction C.p (h+1)) (s q) (v q)
  let Γ := fun q : U=>observed Λ (ζ' q) (s q) (v q) (height C) E
  let F := fun q : U=>obs E (raw (k (v q)) (b q))
  let W := fun q=>curvature C g.radPos D E (k (v q)) (b q) (v q)
  let C₀ := fun q=>∫y,W q y ∂Γ q
  have ms : Measurable s := (clip_meas _).comp measurable_snd.fst
  have mv : Measurable v := measurable_const.max measurable_snd.snd
  have mt : Measurable t := by unfold t allowed;fun_prop
  have hs (q : U) : s q∈Icc (0:ℝ) (1/16) := clip_mem (by norm_num) q.2.1
  have hv (q : U) : 10≤v q := le_max_left _ _
  have hξ : 0<theta C := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  obtain ⟨mk,hk⟩ := V0808CanonicalOldLikelihood.actual C.frame h hξ hist step
  have hB (q : U) : compactPath (h:=h) (v q) (fun _=>uniformRetained ζ (s q) (t q)) 0=b q := by
    rw [V0808UniformGainColumn.literal ζ (s q) (allowed q.1)]
    rw [←geometry_cast_scale (height C) r.red (allowed q.1)]
    exact (V0808GainNativeTangents.physical C.p1 _ (hs q) (hv q)).2.1
  obtain ⟨mb,_⟩ := V0808GainChronologicalJointPayBorel.uniform_columns ζ s t v ms mt mv
  simp_rw [hB] at mb
  have mW : Measurable W.uncurry :=
    curvature_measurable C g.radPos g.radBound D E g.inverse k mk
      (fun p hp=>⟨(hk p hp).1,(hk p hp).2.1⟩) v mv hv b mb
  have mF : Measurable F.uncurry :=
    V0808MixedT4NativeDensityBorelCore.obs_raw_meas E g.inverse k mk (b ∘ Prod.fst)
      (fun i=>(mb i).comp measurable_fst) (v ∘ Prod.fst) (mv.comp measurable_fst) Prod.snd measurable_snd
  let : SFinite (vol d (M C.p h)) := by unfold vol; infer_instance
  have mC : Measurable C₀ := by
    have mm : Measurable (fun q : U=>∫y,F q y*W q y ∂vol d (M C.p h)) :=
      (mF.mul mW).stronglyMeasurable.integral_prod_right'.measurable
    convert mm using 1
    funext q
    obtain ⟨hd,_,hpos⟩ := V0806NativeFixedLengthDensity.actual Λ C.p1 (ζ' q) (height C)
      (hs q) (hv q) (k (v q)) (hk _ (hv q)).1 (hk _ (hv q)).2.1 (hk _ (hv q)).2.2 E g.smooth g.inverse
    have hDensity : Γ q=(vol d (M C.p h)).withDensity (fun y=>ENNReal.ofReal (F q y)) := hd
    change (∫y,W q y ∂Γ q)=_
    calc
      (∫y,W q y ∂Γ q) =
          ∫y,W q y ∂((vol d (M C.p h)).withDensity (fun y=>ENNReal.ofReal (F q y))) :=
        congrArg (fun μ : Measure (S C)=>∫y,W q y ∂μ) hDensity
      _ = ∫y,F q y*W q y ∂vol d (M C.p h) := by
        have mFq : Measurable (fun y : S C=>ENNReal.ofReal (F q y)) :=
          (mF.comp measurable_prodMk_left).ennreal_ofReal
        have hFq : ∀ᵐ y ∂vol d (M C.p h),ENNReal.ofReal (F q y)<⊤ :=
          ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)
        calc
          _ = ∫y,(ENNReal.ofReal (F q y)).toReal • W q y ∂vol d (M C.p h) :=
            integral_withDensity_eq_integral_toReal_smul mFq hFq (W q)
          _ = _ := by
            apply integral_congr_ae
            exact ae_of_all _ (fun y=>by
              change (ENNReal.ofReal (F q y)).toReal*W q y=F q y*W q y
              rw [ENNReal.toReal_ofReal (hpos y).le])
  let μ := law d (step+1)
  let ρ := bracketMeasure C.L
  let : IsProbabilityMeasure μ := by unfold μ;infer_instance
  let : SFinite ρ := by unfold ρ bracketMeasure;infer_instance
  let G := fun q : T2=>∫p,C₀ (q.1,(q.2,p)) ∂ρ
  have mG : Measurable G := by
    exact (mC.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  have hSupp : ∀ᵐ s ∂μ,s∈Icc (0:ℝ) (1/16) := VisitPathLengthFTC.support d (step+1)
  have hG (ϑ : ℝ) : ∀ᵐ s ∂μ,G (ϑ,s)=Kpath C Λ (scalePath C r ϑ) s := by
    obtain ⟨_,_,hRead⟩ := V0808GainChronologicalLeadingProduct.actual C r hist step ν
      (scaledReduction r.red (allowed ϑ)) E c g.smooth g.inverse g.pos g.spare g.shift
      g.coef g.radPos g.radBound g.cent μ hSupp hKL
    rw [geometry_uniform_at C r ϑ]
    exact hRead
  have hU : (angleProfile C (step+1) Λ r)=fun θ=>∫s,G (θ,s) ∂μ := by
    funext θ
    exact integral_congr_ae ((hG θ).mono (fun _ h=>h.symm))
  have hI : (weightedProfile C (step+1) Λ r)=fun θ=>∫s,s*G (θ,s) ∂μ := by
    funext θ
    apply integral_congr_ae
    exact (hG θ).mono (fun s hs=>congrArg (fun x=>s*x) hs.symm)
  have mU : Measurable (angleProfile C (step+1) Λ r) := by
    rw [hU]
    exact mG.stronglyMeasurable.integral_prod_right'.measurable
  have mI : Measurable (weightedProfile C (step+1) Λ r) := by
    rw [hI]
    exact (measurable_snd.mul mG).stronglyMeasurable.integral_prod_right'.measurable
  have hCap (θ : ℝ) : |angleProfile C (step+1) Λ r θ|≤uniformCurvatureCap C Λ ν := by
    unfold angleProfile
    rw [abs_of_nonneg (integral_nonneg (fun _=>ENNReal.toReal_nonneg))]
    refine (integral_mono (finite_curvature C Λ ν hKL (scalePath C r θ) μ).2
      (integrable_const (uniformCurvatureCap C Λ ν)) (fun s=>?_)).trans_eq (by simp)
    unfold Kpath rowZ uniformCurvatureCap
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (V0808GainTableRowFinite.row C r.start.property r.clock Λ ν hKL (scalePath C r θ).red r.row s)
  have iU : Integrable (angleProfile C (step+1) Λ r) angleLaw :=
    Integrable.of_bound mU.aestronglyMeasurable (uniformCurvatureCap C Λ ν)
      (ae_of_all _ (fun θ=>by simpa only [Real.norm_eq_abs] using hCap θ))
  have iI : Integrable (weightedProfile C (step+1) Λ r) angleLaw := by
    apply iU.mono' mI.aestronglyMeasurable
    exact ae_of_all _ (fun θ=>by
      obtain ⟨hW,hCmp⟩ := weightedProfile_le C (step+1) Λ ν hKL r θ
      simpa only [Real.norm_of_nonneg hW] using hCmp)
  exact ⟨mU,mI,iU,iI⟩

end
end ColdStartV13.V0808GainChronologicalAngularProfiles
#assert_standard_axioms ColdStartV13.V0808GainChronologicalAngularProfiles.actual
