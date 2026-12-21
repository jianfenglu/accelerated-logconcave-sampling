import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainCompactStaticRead
import ColdStartV13.V0808GainChronologicalCurvature
import ColdStartV13.V0808GainAllChartBook
import ColdStartV13.VisitStackAuxiliaryFixedLengthMomentumEnergy
import ColdStartV13.V0808GainStockScoreChronological
import ColdStartV13.V0808GainB2SelectedAv

/-! The true unaugmented upper momentum-curvature square for both
chronological mixed frames. Keep the original controller M, not a
whole-bill substitute, at the deterministic sampled-length cutoff. -/
namespace ColdStartV13.V0808GainChronologicalSelectedStatic
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitActualPathHessianPrice (pathRadius)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot)
open ColdStartV13.V0808PaidGainHessian (root root_geometry)
open ColdStartV13.V0808GainStockScoreChronological (Admissible)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitCoefficientSplitArray (keep)
open ColdStartV13.VisitActualPathHessianPrice (pathRead)
open ColdStartV13.V0808GainB2IntegratedGeometry (spare spare_sq_le)
open ColdStartV13.V0808GainB2SelectedAv (oldLikelihood)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.V0808GainAllChartBook (height)
open ColdStartV13.V0808GainMaximumReadback (Path rowZ t₀ Kpath charge flatten)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.VisitLengthDensity (law hi)
open ColdStartV13.VisitLengthEnds (cutoffConstant)
open scoped ContDiff ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

def profile (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (E : State d (M C.p h)≃State d (M C.p h))
    (D : ArraySpace (M C.p h) d→L[ℝ]X) (ρ : ℝ) (hρ : 0<ρ) (k : ℝ→Joint X→ℝ)
    (s p : ℝ) : ℝ≥0∞ :=
  let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
  ∫⁻ y,ENNReal.ofReal (‖root C ρ hρ (y.1+D y.2)
    (spare C ζ s p • observedMark (k p) p b E y)‖^2) ∂observed Λ ζ s p H E

/-- For the terminal precision windows only, control the same native
curvature by the actual normalized old momentum entropy at the same p.
This is also a finiteness proof before converting the high bill to ℝ. -/
theorem terminal (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p C.H) (E : State d (M C.p h)≃State d (M C.p h))
    (hE : Continuous E) (hI : Continuous E.symm)
    (D : ArraySpace (M C.p h) d→L[ℝ]X) {ρ : ℝ} (hρ : 0<ρ) (hOne : ρ≤1)
    (k : ℝ→Joint X→ℝ) (hk : Admissible Λ k) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) {τ : ℝ} (hτ : τ^2≤1) :
    ENNReal.ofReal (τ^2)*profile C H Λ ζ E D ρ hρ k s p≤
      ENNReal.ofReal C.a*(ENNReal.ofReal (3*p)*Data.excess Λ ν) := by
  let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
  let Γ := observed Λ ζ s p H E
  let Z := observedMark (k p) p b E
  let q := spare C ζ s p
  let B := fun y : State d (M C.p h)=>root C ρ hρ (y.1+D y.2)
  have hPrice (y : State d (M C.p h)) :
      ENNReal.ofReal (‖B y (q • Z y)‖^2)≤ENNReal.ofReal C.a*ENNReal.ofReal (‖Z y‖^2) := by
    have hR : ‖B y (q • Z y)‖≤Real.sqrt C.a*‖q • Z y‖ :=
      ((B y).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((root_geometry C hρ hOne).2.1 _) (norm_nonneg _))
    have hR₂ := pow_le_pow_left₀ (norm_nonneg _) hR 2
    rw [mul_pow,Real.sq_sqrt C.pars.1.le] at hR₂
    have hZ₂ : ‖q • Z y‖^2≤‖Z y‖^2 := by
      rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      exact mul_le_of_le_one_left (sq_nonneg _) (spare_sq_le C ζ s hp)
    rw [←ENNReal.ofReal_mul C.pars.1.le]
    exact ENNReal.ofReal_le_ofReal (hR₂.trans (mul_le_mul_of_nonneg_left hZ₂ C.pars.1.le))
  obtain ⟨hK,hKP,hLaw⟩ := hk p hp
  have hC : (∫⁻ y,ENNReal.ofReal (‖Z y‖^2) ∂Γ)≤ENNReal.ofReal (3*p)*Data.excess Λ ν :=
    VisitStackAuxiliaryFixedLengthMomentumEnergy.actual Λ ν hKL C.p1 ζ H hs hp E hE hI
      (k p) hK hKP hLaw
  calc
    _≤1*profile C H Λ ζ E D ρ hρ k s p := mul_le_mul' (ENNReal.ofReal_le_one.mpr hτ) le_rfl
    _=∫⁻ y,ENNReal.ofReal (‖B y (q • Z y)‖^2) ∂Γ := one_mul _
    _≤∫⁻ y,ENNReal.ofReal C.a*ENNReal.ofReal (‖Z y‖^2) ∂Γ := lintegral_mono hPrice
    _=ENNReal.ofReal C.a*(∫⁻ y,ENNReal.ofReal (‖Z y‖^2) ∂Γ) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _≤_ := mul_le_mul' le_rfl hC

/-- The exact normal high curvature, on a chart chosen earlier by the
chronological side receiver. Changing the gain interpolation changes
only the retained reduction, never the native selected chart or clock. -/
theorem actual (C : Data d) (p : Path C) (ζ : Reduction C.p C.H)
    (step depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ)
    (ν : Measure X) [IsProbabilityMeasure ν] (Ipos : ℝ≥0∞) (hIp : Ipos≠⊤)
    (E : State d (M C.p (C.H-1))≃State d (M C.p (C.H-1)))
    (D : ArraySpace (M C.p (C.H-1)) d→L[ℝ]X)
    (hE : Continuous E) (hI : Continuous E.symm)
    {ρ : ℝ} (hρ : 0<ρ) (hOne : ρ≤1) (hPhys : ρ=pathRadius (C.w p.start p.clock p.row).d)
    (hCenter : ∀ x y,(E (take (height C) (x,y))).1+D (E (take (height C) (x,y))).2=
      pathRead x (C.w p.start p.clock p.row).d (C.obs p.start p.clock p.row x) (keep y)) :
    let Λ := phaseLaw C.frame depth ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (step+1)).1
    let k := oldLikelihood C depth ξ history step
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    let Q := fun s=>∫⁻v,profile C (height C) Λ ζ E D ρ hρ k s (max 10 v) ∂bracketMeasure C.L
    let τ := t₀ C p
    (∀s∈Icc (0:ℝ) hi,Q s≤rowZ C Λ {p with red:=ζ} s) ∧
    (∫⁻s,ENNReal.ofReal (τ^2)*Q s ∂survivalMeasure d step)≤C.maximum step Λ ∧
    (∫⁻s,ENNReal.ofReal (τ^2)*Q s ∂law d step)≤
      ENNReal.ofReal (cutoffConstant C.L*(C.maximum step Λ).toReal+
        (V0808GainTailNumerics.coeff C).toReal*C.a*(V0808GainAvTail.bill C step Λ ν Ipos).toReal) := by
  intro Λ k hKL Q τ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (step+1)).1
  let r : Path C := {p with red:=ζ}
  let Y := rowZ C Λ r
  have hMom := (V0808CanonicalOldLikelihood.actual C.frame depth hξ history step).2
  have hQ (s : ℝ) (hs : s∈Icc (0:ℝ) hi) : Q s≤Y s := by
    have hR := V0808GainCompactStaticRead.actual C (height C) p.start.property p.clock p.row
      Λ ζ hs E hE hI D hρ hOne hPhys hCenter k
      (fun v hv=>(hMom v hv).1) (fun v hv=>(hMom v hv).2.1)
      (fun v hv=>(hMom v hv).2.2)
    rw [show Y s=C.Z p.start.property p.clock Λ ζ p.row s from rfl,←hR]
    apply lintegral_mono
    intro v
    apply lintegral_mono
    intro y
    apply ENNReal.ofReal_le_ofReal
    rw [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (spare_sq_le C ζ s (le_max_left _ _))
  refine ⟨hQ,?_,?_⟩
  · calc
      _≤∫⁻s,ENNReal.ofReal (τ^2)*Y s ∂survivalMeasure d step := by
        apply lintegral_mono_ae
        filter_upwards [VisitCoefficientNativeOmegaTonelli.survival_support d step] with s hs
        exact mul_le_mul' le_rfl (hQ s hs)
      _≤_ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        change charge C step Λ r≤C.maximum step Λ
        rw [flatten C step Λ]
        exact le_iSup _ r
  · have hMe : Measurable Y := C.measurable_Z r.start.property r.clock Λ r.red r.row
    let B := ENNReal.ofReal (5*C.a*VisitCoefficientPrecisionCeiling.cap C)*Data.excess Λ ν
    have hY (s : ℝ) : Y s≤B :=
      V0808GainTableRowFinite.row C r.start.property r.clock Λ ν hKL r.red r.row s
    have hB : B≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hFin : (∫⁻s,ENNReal.ofReal (τ^2)*Y s ∂law d step)≠⊤ := by
      apply ne_top_of_le_ne_top (b:=ENNReal.ofReal (τ^2)*B)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB)
      calc
        _≤∫⁻_s : ℝ,ENNReal.ofReal (τ^2)*B ∂law d step :=
          lintegral_mono (fun s=>mul_le_mul' le_rfl (hY s))
        _=_ := by rw [lintegral_const,measure_univ,mul_one]
    have hRead : (∫⁻s,ENNReal.ofReal (τ^2)*Y s ∂law d step).toReal=
        τ^2*(∫s,Kpath C Λ r s ∂law d step) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (sq_nonneg τ)]
      apply congrArg (fun x : ℝ=>τ^2*x)
      exact (integral_toReal hMe.aemeasurable
        (ae_of_all _ (fun s=>lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top hB (hY s))))).symm
    calc
      _≤∫⁻s,ENNReal.ofReal (τ^2)*Y s ∂law d step := by
        apply lintegral_mono_ae
        filter_upwards [VisitPathLengthFTC.support d step] with s hs
        exact mul_le_mul' le_rfl (hQ s hs)
      _≤_ := by
        rw [←ENNReal.ofReal_toReal hFin,hRead]
        exact ENNReal.ofReal_le_ofReal (V0808GainChronologicalCurvature.av_bound C step Λ ν hKL Ipos hIp r)

end
end ColdStartV13.V0808GainChronologicalSelectedStatic
#assert_standard_axioms ColdStartV13.V0808GainChronologicalSelectedStatic.terminal
#assert_standard_axioms ColdStartV13.V0808GainChronologicalSelectedStatic.actual
