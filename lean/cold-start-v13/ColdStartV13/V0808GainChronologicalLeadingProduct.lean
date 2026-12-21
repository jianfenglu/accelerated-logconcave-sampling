import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalObservedBorel
import ColdStartV13.V0808GainChronologicalColumnBorel
import ColdStartV13.V0808GainCompactStaticRead
import ColdStartV13.V0808GainChronologicalCurvatureField
import ColdStartV13.V0808GainTableRowFinite
import ColdStartV13.VisitStackAuxiliaryFixedLengthMomentumEnergy
import ColdStartV13.V0808GainB2SelectedAv
import ColdStartV13.V0808GainAllChartBook
import ColdStartV13.V0808GainMaximumReadback
import ColdStartV13.VisitStackAuxiliaryFixedLengthNativeMark

/-! Exact pre-precision leading curvature. Its absolute integrability
is from the actual (nonnegative) fixed-time row, not from an assumed
bound on the full signed derivative. -/
namespace ColdStartV13.V0808GainChronologicalLeadingProduct
open Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom peek)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed take)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitCoefficientSplitArray (keep)
open VisitCoefficientPhysicalPath (retained)
open V0808GainNativeTangents (compactPath)
open VisitActualPathHessianPrice (pathRadius pathRead)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitTranslatedReferenceHessian (center)
open VisitTerminalCharts (clip clip_eq clip_mem clip_meas)
open V0808PaidGainHessian (root root_geometry)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open V0808GainB2SelectedAv (oldLikelihood)
open V0808GainMaximumReadback (Path Kpath rowZ)
open V0808GainAllChartBook (height)
open V0808GainChronologicalFullRateSplit (curvature)
open V0808GainStockScoreChronological (Admissible)
open OuterTableColumns (bracketMeasure)
open scoped ContDiff ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "N" C:max => physicalCount (Data.p C) h+size (Data.p C) h
local notation "T" => ℝ×ℝ

theorem square_state (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p C.H) {s p r : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (hr : 0<r) (hr₁ : r≤1) (E : S C≃S C) (hE : Continuous E) (hI : Continuous E.symm)
    (D : ArraySpace (M C.p h) d→L[ℝ]X) (k : ℝ→VisitJointPhaseWhite.Joint X→ℝ) (hk : Admissible Λ k) :
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    let W := curvature C hr D E (k p) b p
    let Γ := observed Λ ζ s p H E
    Integrable W Γ := by
  intro b W Γ
  obtain ⟨hK,hP,hLaw⟩ := hk p hp
  let Z := observedMark (k p) p b E
  have mZ : Continuous Z :=
    VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark p b E hI (k p) hK hP
  have mW : Continuous W := by
    change Continuous (fun y:S C=>‖root C r hr (y.1+D y.2) (Z y)‖^2)
    exact (((root_geometry C hr hr₁).1.comp (continuous_fst.add (D.continuous.comp continuous_snd))).clm_apply
      mZ).norm.pow 2
  have hZ : (∫⁻ y,ENNReal.ofReal (‖Z y‖^2) ∂Γ)≤ENNReal.ofReal (3*p)*Data.excess Λ ν :=
    VisitStackAuxiliaryFixedLengthMomentumEnergy.actual Λ ν hKL C.p1 ζ H hs hp E hE hI (k p) hK hP hLaw
  have hW (y : S C) : W y≤C.a*‖Z y‖^2 := by
    have h := ((root C r hr (center D y)).le_opNorm (Z y)).trans
      (mul_le_mul_of_nonneg_right ((root_geometry C hr hr₁).2.1 (center D y)) (norm_nonneg _))
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow,Real.sq_sqrt C.pars.1.le] at h'
    exact h'
  refine ⟨mW.measurable.aestronglyMeasurable,?_⟩
  have hPay : (∫⁻ y,ENNReal.ofReal (W y) ∂Γ)≤
      ENNReal.ofReal C.a*(ENNReal.ofReal (3*p)*Data.excess Λ ν) := by
    calc
      _ ≤∫⁻ y,ENNReal.ofReal C.a*ENNReal.ofReal (‖Z y‖^2) ∂Γ := by
        apply lintegral_mono
        intro y
        change ENNReal.ofReal (W y) ≤ ENNReal.ofReal C.a * ENNReal.ofReal (‖Z y‖^2)
        rw [←ENNReal.ofReal_mul C.pars.1.le]
        exact ENNReal.ofReal_le_ofReal (hW y)
      _ = ENNReal.ofReal C.a*(∫⁻ y,ENNReal.ofReal (‖Z y‖^2) ∂Γ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul' le_rfl hZ
  rw [hasFiniteIntegral_iff_norm]
  have nW (y : S C) : 0≤W y := sq_nonneg _
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (nW _)]
  exact hPay.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))

set_option linter.unusedVariables false in
theorem actual (C : Data d) (path : Path C) (hist : ℕ→ℝ×ℝ) (step : ℕ)
    (ν : Measure X) [IsProbabilityMeasure ν] (ζ : Reduction C.p C.H)
    (E : State d (M C.p (C.H-1))≃State d (M C.p (C.H-1)))
    (c : Fin (M C.p (C.H-1))→ℝ) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀y,(E y).1=y.1)
    (hSp : ∀y,peek (Fin.last ((physicalCount C.p (C.H-1)+size C.p (C.H-1)))) (E y)=peek (Fin.last ((physicalCount C.p (C.H-1)+size C.p (C.H-1)))) y)
    (hShift : ∀y z,E (y+atom (Fin.last ((physicalCount C.p (C.H-1)+size C.p (C.H-1)))) z)=E y+atom (Fin.last ((physicalCount C.p (C.H-1)+size C.p (C.H-1)))) z)
    (hc : c (Fin.last ((physicalCount C.p (C.H-1)+size C.p (C.H-1))))=0)
    (hr : 0<pathRadius (C.w path.start path.clock path.row).d)
    (hr₁ : pathRadius (C.w path.start path.clock path.row).d≤1)
    (hCtr : ∀x y,(E (take (height C) (x,y))).1+(lift (d:=d) c).adjoint (E (take (height C) (x,y))).2=
      pathRead x (C.w path.start path.clock path.row).d (C.obs path.start path.clock path.row x) (keep y))
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hSupp : ∀ᵐ s ∂μ,s∈Icc (0:ℝ) (1/16)) :
    let h := C.H-1
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    let D := (lift (d:=d) c).adjoint
    let k := oldLikelihood C h ξ hist step
    let H := height C
    let r := pathRadius (C.w path.start path.clock path.row).d
    let s' := fun q : T=>clip (1/16) q.1
    let p' := fun q : T=>max 10 q.2
    let b := fun q=>column (H ▸ ζ : Reduction C.p (h+1)) (s' q) (p' q)
    let W := fun q=>curvature C hr D E (k (p' q)) (b q) (p' q)
    let Γ := fun q=>observed Λ ζ (s' q) (p' q) H E
    let Cₛ := fun q=>∫y,W q y ∂Γ q
    Measurable Cₛ ∧ Integrable Cₛ (μ.prod (bracketMeasure C.L)) ∧
      (∀ᵐ s ∂μ,(∫p,Cₛ (s,p) ∂bracketMeasure C.L)=Kpath C Λ {path with red:=ζ} s) := by
  intro h ξ Λ hKL D k H r s' p' b W Γ Cₛ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  obtain ⟨mk,hk⟩ := V0808CanonicalOldLikelihood.actual C.frame h hξ hist step
  let ζ₀ := (H ▸ ζ : Reduction C.p (h+1))
  let a := fun q : T=>retained C.p (h+1) ζ₀ (s' q)
  have ms' : Measurable s' := (clip_meas _).comp measurable_fst
  have mp' : Measurable p' := measurable_const.max measurable_snd
  have hp (q : T) : 10≤p' q := le_max_left _ _
  have hs (q : T) : s' q∈Icc (0:ℝ) (1/16) := clip_mem (by norm_num) _
  have ma (i : Fin (Total C.p (h+1))) : Measurable (fun q=>a q i) := ms'.mul_const _
  obtain ⟨mb,_⟩ := V0808GainChronologicalJointPayBorel.column_meas
    (h:=h) p' mp' a (fun _ _=>0) ma (fun _=>measurable_const)
  have hCol (q : T) : compactPath (h:=h) (p' q) (fun _=>a q) 0=b q :=
    (V0808GainNativeTangents.physical C.p1 ζ₀ (hs q) (hp q)).2.1
  simp_rw [hCol] at mb
  have mW : Measurable W.uncurry :=
    V0808GainChronologicalFullRateSplit.curvature_measurable C hr hr₁ D E hI k mk
      (fun p hp=>⟨(hk p hp).1,(hk p hp).2.1⟩) p' mp' hp b mb
  have mC : Measurable Cₛ :=
    (V0808GainChronologicalObservedBorel.actual C H Λ ζ Prod.fst Prod.snd
      measurable_fst measurable_snd E hE hI k mk hk W.uncurry mW (fun _=>0) measurable_const).1
  have hw (q : T) : Integrable (W q) (Γ q) :=
    square_state C H Λ ν hKL ζ (clip_mem (by norm_num) q.1) (le_max_left _ _) hr hr₁ E hE.continuous
      hI.continuous D k hk
  have nC (q : T) : 0≤Cₛ q := integral_nonneg (fun _=>sq_nonneg _)
  have hReal (q : T) : ENNReal.ofReal (Cₛ q)=∫⁻ y,ENNReal.ofReal (W q y) ∂Γ q :=
    ofReal_integral_eq_lintegral_ofReal (hw q) (ae_of_all _ (fun _=>sq_nonneg _))
  let V := fun s=>rowZ C Λ {path with red:=ζ} s
  let B := ENNReal.ofReal (5*C.a*VisitCoefficientPrecisionCeiling.cap C)*Data.excess Λ ν
  have hRead {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) :
      (∫⁻ p,ENNReal.ofReal (Cₛ (s,p)) ∂bracketMeasure C.L)=V s := by
    simp_rw [hReal]
    dsimp only [W,Γ,b,p',s']
    simp_rw [clip_eq hs]
    exact V0808GainCompactStaticRead.actual C H path.start.property path.clock path.row Λ ζ hs
      E hE.continuous hI.continuous D hr hr₁ rfl hCtr k
      (fun p hp=>(hk p hp).1) (fun p hp=>(hk p hp).2.1) (fun p hp=>(hk p hp).2.2)
  have hCap (s : ℝ) : V s≤B := V0808GainTableRowFinite.row C path.start.property path.clock Λ ν hKL ζ path.row s
  let ρ := bracketMeasure C.L
  let : SFinite ρ := by unfold ρ bracketMeasure; infer_instance
  have iC : Integrable Cₛ (μ.prod ρ) := by
    refine ⟨mC.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (nC _)]
    rw [lintegral_prod _ mC.ennreal_ofReal.aemeasurable]
    calc
      _≤∫⁻ _ : ℝ,B ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hSupp] with s hs
        exact (hRead hs).trans_le (hCap s)
      _<⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) (measure_lt_top _ _)
  refine ⟨mC,iC,?_⟩
  filter_upwards [hSupp,iC.prod_right_ae] with s hs hi
  have hEq := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun p=>nC (s,p)))
  rw [hRead hs] at hEq
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (fun p=>nC (s,p))),V,Kpath] using
    congrArg ENNReal.toReal hEq

end
end ColdStartV13.V0808GainChronologicalLeadingProduct
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLeadingProduct.square_state
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLeadingProduct.actual
