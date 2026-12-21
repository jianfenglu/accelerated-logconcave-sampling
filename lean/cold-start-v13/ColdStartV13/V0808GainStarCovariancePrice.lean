import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarCovariance
import ColdStartV13.V0808GainStarChartBinding
import ColdStartV13.V0808GainStarNativeB2
import ColdStartV13.V0808GainTableRough
import ColdStartV13.V0808GainB2SelectedAv
import ColdStartV13.V0808GainAvTail
import ColdStartV13.VisitOmegaFTC
import ColdStartV13.VisitStackAuxiliaryFixedLengthNativeMark

/-! Price the literal upper covariance on the wide original stock
curvature bank and transport it through the same chart E. This is a
normal-window bound on precisely the mark in the sharp paired score. -/
namespace ColdStartV13.V0808GainStarCovariancePrice
open Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M)
open VisitStackAuxiliaryBPDeckFits (oneClock)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed take)
open VisitStackAuxiliaryFixedLengthHstarPayoff (readMark markRow)
open VisitCoefficientWeightedTable (weighted billRows history)
open VisitCoefficientTableSelection (row_le)
open VisitCoefficientIntegratedTable (hist)
open VisitCoefficientOmegaPrice (table)
open VisitCoefficientNativeOmegaTonelli (survival_support)
open VisitCoefficientSplitArray (keep)
open VisitActualPathHessianPrice (pathRead pathRadius)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainStarPreshearPayoff (starCoeff)
open V0808GainStarCovariance (covariance)
open V0808GainB2IntegratedGeometry (spare spare_sq_le)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSparePhysical (precisionGain)
open VisitJointPhaseWhite (Joint)
open RelativeDeBruijn (densityLaw)
open V0808PaidGainHessian (prior root root_geometry)
open VisitPositionHessianRoot (hessianRoot_inner hessianRoot_adjoint)
open GaussianConvolution (smoothedPotential smoothedPotential_contDiff)
open ForceMixing (smoothHessian)
open SmoothGibbsCurvature (v13_normalized_posterior_curvature)
open VisitTerminalCharts (clip clip_eq)
open VisitLengthDensity (law hi)
open VisitLengthEnds (cutoffConstant)
open ClockSurvivalTablePrice (survivalMeasure)
open OuterTableColumns (bracketMeasure)
open V0808GainAvTail (bill)
open private rpos rle from ColdStartV13.V0808GainStarUpperPair
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "Y" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d
local notation "R₀" => Real.sqrt (3/4:ℝ)

private theorem selected_center (C : Data d) (H : C.H=h+1)
    (E : S C≃S C) (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice) :
    pathRadius (C.w t u (some none)).d=R₀ ∧
      ∀ (x : X) (y : Y C),(E (take H (x,y))).1+(lift c).adjoint (E (take H (x,y))).2=
        pathRead x (C.w t u (some none)).d (C.obs t u (some none) x) (keep y) := by
  have hh : h=C.H-1 := by omega
  subst h
  obtain ⟨H₀,E₀,c₀,hStar₀,_,_,_,_,_,_,hRadius,hpos,_,hCentre,_⟩ :=
    V0808GainEndpointStarMaterial.actual C ht u
  obtain ⟨e,hE₀,hPost⟩ := V0808GainStarChartBinding.post_rows C H₀ E₀ c₀ hStar₀ 0 0
  have hE : E=E₀ :=
    (V0808GainStarChartBinding.actual C H E c hStar e 0 0 hPost).trans hE₀.symm
  have hc₀ : c₀=starCoeff C.p (C.H-1) := hStar₀.choose_spec.2.1
  have hc : c=c₀ := hStar.choose_spec.2.1.trans hc₀.symm
  have hr : (pathRadius (C.w t u (some none)).d)^2=3/4 := by
    rw [hRadius,hc₀,V0808GainStarPreshearPayoff.mass]
    norm_num
  refine ⟨(Real.sqrt_sq hpos.le).symm.trans (congrArg Real.sqrt hr),?_⟩
  intro x y
  rw [hE,hc]
  exact hCentre x y

private theorem root_sq (C : Data d) (x z : X) :
    ‖root C R₀ rpos x z‖^2=smoothHessian (prior C) R₀ x z z := by
  let J := smoothedPotential (prior C) R₀
  have hJ : ContDiff ℝ 2 J := smoothedPotential_contDiff (prior C) rpos
  have hPSD (x v : X) : 0≤fderiv ℝ (fderiv ℝ J) x v v := by
    have h := (v13_normalized_posterior_curvature C.hk C.pars.1 rpos rle C.hsc
      (C.hU.differentiable one_ne_zero) C.hlip C.x₀ C.hmode).2.1 x v
    exact (mul_nonneg (div_nonneg C.pars.1.le
      (add_nonneg (zero_le_one.trans C.hk) C.pars.1.le)) (sq_nonneg ‖v‖)).trans h.1
  have h := hessianRoot_inner J hJ hPSD x z z
  rw [hessianRoot_adjoint,real_inner_self_eq_norm_sq] at h
  exact h

theorem at_precision (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (k : ℝ→Joint X→ℝ) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (hk : ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p)) :
    (∫⁻ y,covariance C H E c ζ k s p y ∂observed Λ ζ s p H E)≤
      ∫⁻ x,billRows C (1/2) (oneClock C) (Λ.condKernel x) x ζ s p ∂Λ.fst := by
  let t : ℝ := 1/2
  let u := oneClock C
  have ht : t∈Icc 0 (1/2) := by norm_num [t]
  obtain ⟨_,_,hE,hI,_,_,_⟩ := V0808GainStarNativeB2.material C H E c hStar
  obtain ⟨hr,hcenter⟩ := selected_center C H E c hStar ht u
  let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
  let D := (lift (d:=d) c).adjoint
  let Z := observedMark (k p) p b E
  have mCov : Measurable (covariance C H E c ζ k s p) := by
    let c₀ : S C→X := fun y=>y.1+D y.2
    have hc : Continuous c₀ := continuous_fst.add (D.continuous.comp continuous_snd)
    have hz : Continuous Z := VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark
      p b E hI.continuous (k p) hk.1 hk.2.1
    exact ((((root_geometry C rpos rle).1.comp hc).clm_apply
      (hz.const_smul (spare C ζ s p))).norm.pow 2).measurable.ennreal_ofReal
  have hRead := VisitStackAuxiliaryFixedLengthNativeMark.at_keep Λ C.p1 ζ H hs hp E
    (k p) hk.1 hk.2.1 hk.2.2
  have hP : ∀ᵐ x ∂Λ.fst,∀ y : Y C,
      covariance C H E c ζ k s p (E (take H (x,y)))≤
        1*weighted t (fun j=>markRow C t u (Λ.condKernel x) x ζ s p j y) := by
    filter_upwards [hRead] with x hx
    intro y
    let z := readMark C (Λ.condKernel x) ζ s p y
    let X₀ := pathRead x (C.w t u (some none)).d (C.obs t u (some none) x) (keep y)
    have hZ : Z (E (take H (x,y)))=z := hx y
    change ENNReal.ofReal (‖root C R₀ rpos
      ((E (take H (x,y))).1+D (E (take H (x,y))).2)
      (spare C ζ s p • Z (E (take H (x,y))))‖^2)≤_
    rw [hZ,hcenter,one_mul]
    change ENNReal.ofReal (‖root C R₀ rpos X₀ (spare C ζ s p • z)‖^2)≤_
    calc
      _≤ENNReal.ofReal (‖root C R₀ rpos X₀ z‖^2) := by
        apply ENNReal.ofReal_le_ofReal
        rw [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
        exact mul_le_of_le_one_left (sq_nonneg _) (spare_sq_le C ζ s hp)
      _=markRow C t u (Λ.condKernel x) x ζ s p (some none) y := by
        change ENNReal.ofReal (‖root C R₀ rpos X₀ z‖^2)=
          ENNReal.ofReal (smoothHessian (prior C) (pathRadius (C.w t u (some none)).d) X₀ z z)
        rw [root_sq,hr]
      _≤_ := row_le t (fun j : C.Idx=>markRow C t u (Λ.condKernel x) x ζ s p j y)
        (none : ClockScheduledTableAddresses.Discrete C.p C.H)
  have h := VisitStackAuxiliaryFixedLengthOmegaW.at_length C H ht u Λ ζ hs hp E hE.continuous.measurable
    1 (by simp) _ mCov hP
  simpa only [one_mul] using h

/-- Both length laws retain the same original Γ. The actual normalized
bracket is paid by the stock curvature bank; the Av cutoff is the
same one as for all the original errors. -/
theorem both (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p C.H) (k : ℝ→Joint X→ℝ)
    (hk : ∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p))
    (Ipos : ℝ≥0∞) :
    let V := fun s=>∫⁻p,∫⁻ y,covariance C H E c ζ k s (max 10 p) y
      ∂observed Λ ζ s (max 10 p) H E ∂bracketMeasure C.L
    (∫⁻ s,V s ∂survivalMeasure d step)≤Data.pricePolynomial C.q⁻¹*bill C step Λ ν Ipos ∧
    (∫⁻ s,V s ∂law d step)≤
      (ENNReal.ofReal (cutoffConstant C.L)*Data.pricePolynomial C.q⁻¹+V0808GainTailNumerics.coeff C)*
        bill C step Λ ν Ipos := by
  intro V
  let t : ℝ := 1/2
  let u := oneClock C
  have ht : t∈Icc 0 (1/2) := by norm_num [t]
  let J := fun s=>hist C t u Λ ζ (clip (1/16) s)
  have mJ : Measurable J := V0808GainB2SelectedAv.hist_meas C ht u Λ ζ
  have hPt (s : ℝ) (hs : s∈Icc 0 (1/16)) : V s≤J s := by
    change _≤hist C t u Λ ζ (clip (1/16) s)
    rw [clip_eq hs,←V0808GainB2SelectedAv.ordered_hist C ht u Λ ζ hs]
    exact lintegral_mono (fun p=>at_precision C H E c hStar Λ ζ k hs
      (le_max_left 10 p) (hk (max 10 p) (le_max_left _ _)))
  have hJ (s : ℝ) (hs : s∈Icc 0 (1/16)) : J s≤table C ht u Λ ζ s := by
    change hist C t u Λ ζ (clip (1/16) s)≤_
    rw [clip_eq hs]
    exact history C ht u Λ ζ hs
  have hΩ : (∫⁻ s,J s ∂survivalMeasure d step)≤Data.pricePolynomial C.q⁻¹*bill C step Λ ν Ipos :=
    (lintegral_mono_ae ((survival_support d step).mono hJ)).trans (C.eq_table_price step ht u Λ ν hKL ζ Ipos)
  have hTail : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),
      J s≤ENNReal.ofReal (C.q⁻¹^660)*(1+Data.excess Λ ν) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hq : 1≤C.q⁻¹ := (by norm_num : (1:ℝ)≤2).trans (V0808GainTailNumerics.two_le C)
    exact (hJ s ⟨hs.1.le,hs.2.le⟩).trans ((V0808GainTableRough.actual C ht u Λ ν hKL ζ s).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hq (by decide))) (self_le_add_left _ _)))
  have hAv := V0808GainAvTail.actual C step Λ ν Ipos (Data.pricePolynomial C.q⁻¹) 1
    (ENNReal.ofReal_le_one.mpr C.pars.2.1) J mJ (by simpa only [mul_one] using hΩ) hTail
  exact ⟨(lintegral_mono_ae ((survival_support d step).mono hPt)).trans hΩ,
    (lintegral_mono_ae ((VisitOmegaFTC.law_ae_mem_support d step).mono hPt)).trans
      (by simpa only [mul_one] using hAv)⟩

end
end ColdStartV13.V0808GainStarCovariancePrice
#assert_standard_axioms ColdStartV13.V0808GainStarCovariancePrice.at_precision
#assert_standard_axioms ColdStartV13.V0808GainStarCovariancePrice.both
