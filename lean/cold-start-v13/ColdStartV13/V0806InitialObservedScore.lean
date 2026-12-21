import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0806InitialScorePair
import ColdStartV13.V0806ResidualSlice
import ColdStartV13.VisitCoefficientOriginalOmegaBank
import ColdStartV13.VisitTerminalAllMarkShifted
import ColdStartV13.VisitStackAuxiliaryFixedLengthNativeMark
import ColdStartV13.VisitStackOriginalWeightedScore
import ColdStartV13.V0806SignedAmbientJets
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The score-energy payment is exactly the sum of both squared ambient Riesz
components at the observed point, not the energy of a separately sampled
position or an assumed equality of scores. The chosen likelihood and chart
are held fixed in the transport to the original wide source. -/
namespace ColdStartV13.V0806InitialObservedScore
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitStackOriginalWeightedScore (dx dA)
open ColdStartV13.VisitInitialReferencePDE (rdens)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitSparePhysical (basis basis_unit precisionGain)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitLiteralTimeVelocity (chartT)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy)
open ColdStartV13.VisitCoefficientReadJets (z normalizedRead)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select select_root read_keep_root)
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take observed)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitInitialRawMarkDerivative (rawZ)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential)
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {d m h grid H : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m

/-- The real position and array parts of the differential, compared at
observed and raw coordinates, respectively. -/
def cost (C : Data d) (t : ℝ) (i : Fin m) (E : S≃S) (k : Joint X→ℝ) (b : Fin m→ℝ) (y : S) :=
  let P := gibbs (scaledPotential C.U C.a)
  let R := lift (d:=d) (basis i)
  let L := fun w=>Real.log (obs E (raw k b) w/rdens P R t w)
  let L₀ := fun w=>Real.log (raw k b w/rdens P R 0 w)
  let K := fderiv ℝ L y-fderiv ℝ L₀ (E.symm y)
  ENNReal.ofReal (‖dx K‖^2+‖dA K‖^2)

theorem measurable_cost (C : Data d) (t : ℝ) (i : Fin m) (E : S≃S)
    (hI : Measurable E.symm) (k : Joint X→ℝ) (b : Fin m→ℝ) :
    Measurable (cost C t i E k b) := by
  let P := gibbs (scaledPotential C.U C.a)
  let R := lift (d:=d) (basis i)
  let L := fun w=>Real.log (obs E (raw k b) w/rdens P R t w)
  let L₀ := fun w=>Real.log (raw k b w/rdens P R 0 w)
  let K := fun y=>fderiv ℝ L y-fderiv ℝ L₀ (E.symm y)
  have hK : Measurable K := (measurable_fderiv ℝ L).sub ((measurable_fderiv ℝ L₀).comp hI)
  let Q := (compL ℝ X S ℝ).flip (ContinuousLinearMap.inl ℝ X A)
  let B := (compL ℝ A S ℝ).flip (ContinuousLinearMap.inr ℝ X A)
  have hx : Measurable (fun y=>dx (K y)) :=
    (toDual ℝ X).symm.continuous.measurable.comp (Q.continuous.measurable.comp hK)
  have ha : Measurable (fun y=>dA (K y)) :=
    (toDual ℝ A).symm.continuous.measurable.comp (B.continuous.measurable.comp hK)
  exact ((hx.norm.pow_const 2).add (ha.norm.pow_const 2)).ennreal_ofReal

theorem at_input (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    {p : ℝ} (hp : 10≤p) (b : Fin m→ℝ) (i : Fin m)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (E : S≃S) (he : ∀y,E y=chartT C.frame C.p1 (lift (basis i)) (t,y)) (y : S) :
    let R := lift (d:=d) (basis i)
    let o := R.adjoint y.2
    let v := rawZ k p b y
    let s := precisionGain p*b i
    cost C t i E k b (E y) = ENNReal.ofReal (‖V0806NativeRootResidual.side C t y.1 s o v false‖^2+‖V0806NativeRootResidual.side C t y.1 s o v true‖^2) := by
  intro R o v s
  let P := gibbs (scaledPotential C.U C.a)
  let L := fun w=>Real.log (obs E (raw k b) w/rdens P R t w)
  let L₀ := fun w=>Real.log (raw k b w/rdens P R 0 w)
  let K := fderiv ℝ L (E y)-fderiv ℝ L₀ y
  let u := V0806NativeRootResidual.side C t y.1 s o v false
  let q := V0806NativeRootResidual.side C t y.1 s o v true
  have h (w : S) : K w=inner ℝ u w.1+inner ℝ (R q) w.2 :=
    V0806InitialScorePair.actual C ht hp b i k hk hkP E he y w
  have hx : dx K=u := by
    apply ext_inner_right ℝ
    intro a
    rw [dx,toDual_symm_apply]
    change K (a,0)=inner ℝ u a
    have h₀ := h (a,0)
    change K (a,0)=inner ℝ u a+inner ℝ (R q) 0 at h₀
    rwa [inner_zero_right,add_zero] at h₀
  have ha : dA K=R q := by
    apply ext_inner_right ℝ
    intro a
    rw [dA,toDual_symm_apply]
    change K (0,a)=inner ℝ (R q) a
    have h₀ := h (0,a)
    change K (0,a)=inner ℝ u 0+inner ℝ (R q) a at h₀
    rwa [inner_zero_right,zero_add] at h₀
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit i)
  have hN := (R.norm_map_iff_adjoint_comp_self).2 hR
  unfold cost
  simp only [E.symm_apply_apply]
  change ENNReal.ofReal (‖dx K‖^2+‖dA K‖^2)=ENNReal.ofReal (‖u‖^2+‖q‖^2)
  rw [hx,ha,hN]

private theorem root_coeff (hg : 1≤grid) (height : H=h+1) (ζ : Reduction grid H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    precisionGain p*column (height ▸ ζ : Reduction grid (h+1)) s p (slot none)=s := by
  subst H
  have hc := congrFun (VisitStackAuxiliaryFixedLengthColumn.actual (d:=0) hg ζ hs hp).1 (slot none)
  change full (precisionGain p) (retained grid (h+1) ζ s) (select (slot none))=_ at hc
  rw [select_root] at hc
  refine hc.symm.trans ?_
  have hf : (0 : Fin (Total grid (h+1)+1)) = (0 : Fin (Total grid (h+1))).castSucc :=
    Fin.ext rfl
  rw [hf,full,Fin.lastCases_castSucc]
  change s*1=s
  exact mul_one s

private theorem root_read (height : H=h+1) (x : X) (y : ArraySpace (Total grid H+1) d) :
    (lift (d:=d) (basis (slot (p:=grid) (h:=h) none))).adjoint (take height (x,y)).2 =
      readBlock ((0:Fin (Total grid H)).castSucc) y := by
  subst H
  exact (V0806SignedAmbientJets.adjoint_read _ _).trans (read_keep_root y)

/-- The exact fixed-s, fixed-p identity on the observed law. Two-sided
equality, so the bank accounts for the *whole* physical score cost. -/
theorem at_precision (C : Data d) (height : C.H=h+1) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : Measurable E) (hI : Measurable E.symm)
    (he : ∀y,E y=chartT C.frame C.p1 (lift (basis (slot none))) (t,y))
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (hK : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let b := column (height ▸ ζ : Reduction C.p (h+1)) s p
    (∫⁻ w,cost C t (slot none) E k b w ∂observed Λ ζ s p height E)=
      ∫⁻ x,scoreEnergy C t Λ ζ s x p ∂Λ.fst := by
  intro b
  let β := precisionGain p
  let e := full β (retained C.p C.H ζ s)
  have hObs := VisitStackAuxiliaryFixedLengthNativeMark.at_keep Λ C.p1 ζ height hs hp E k hk hkP hK
  rw [VisitStackAuxiliaryFixedLengthObservedLaw.wide_integral Λ ζ s p height E hE _ (measurable_cost _ _ _ _ hI _ _)]
  apply lintegral_congr_ae
  filter_upwards [hObs] with x hx
  apply lintegral_congr
  intro y
  have hMark : rawZ k p b (take height (x,y))=z (Λ.condKernel x) β (normalizedRead β e y) := by
    have := hx y
    unfold VisitActualNativeMomentumEnergy.observedMark at this
    rw [E.symm_apply_apply] at this
    exact this
  have hR := root_read (grid:=C.p) height x y
  have hC := root_coeff C.p1 height ζ hs hp
  have hP := at_input C ht hp b (slot none) k hk hkP E he (take height (x,y))
  dsimp only at hP
  rw [hMark,hR,hC] at hP
  exact hP.trans (V0806ActualResidualBank.initial_eq C ht Λ ζ s hp (x,y))

/-- The clipped-precision score actually integrated on the observed chart. -/
def slice (C : Data d) (height : C.H=h+1) (t : ℝ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (E : State d (M C.p h)≃State d (M C.p h)) (k : ℝ→Joint X→ℝ)
    (ζ : Reduction C.p C.H) (s p : ℝ) : ℝ≥0∞ :=
  ∫⁻ y,cost C t (slot none) E (k p) (column (height ▸ ζ : Reduction C.p (h+1)) s p) y
    ∂observed Λ ζ s p height E

/-- Uniform threshold before selecting the chart, old law or precision:
the complete original score receives both the checked survival tariff
and the rough finite-p extension up to p⋆+6. -/
theorem price :
    ∃ Amin : ℕ,∀ {d h : ℕ} (C : Data d),Amin≤C.A → ∀ (height : C.H=h+1)
      {t : ℝ} (_ht : t∈Icc (0:ℝ) (1/2))
      (E : State d (M C.p h)≃State d (M C.p h)) (_hE : Measurable E) (_hI : Measurable E.symm),
      (∀y,E y=chartT C.frame C.p1 (lift (basis (slot none))) (t,y)) →
      ∀ (step : ℕ) (_u : C.ClockChoice) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
      (ν : Measure (Space d)) [IsProbabilityMeasure ν],klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
      ∀ (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) (k : ℝ→Joint (Space d)→ℝ),
      (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
        (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p)) →
      (∫⁻s,∫⁻p,slice C height t Λ E k ζ s (max 10 p) ∂OuterTableColumns.bracketMeasure C.L
        ∂ClockSurvivalTablePrice.survivalMeasure d step)≤VisitTerminalAllMarkOmega.charge C.q*
          ENNReal.ofReal C.a*VisitTerminalAllMarkOmega.budget C step Λ ν Ipos ∧
      ∀ {s p : ℝ},s∈Icc (0:ℝ) (1/16) → 10≤p → p≤VisitPrecisionAverage.endPoint C.L+6 →
        slice C height t Λ E k ζ s p≤ENNReal.ofReal ((C.q⁻¹)^567)*(1+VisitTerminalNativeTail.Kex Λ ν) := by
  obtain ⟨A₀,hA⟩ := VisitCoefficientOriginalOmegaBank.actual
  obtain ⟨B,hB⟩ := VisitTerminalAllMarkShifted.uniform
  refine ⟨max A₀ B,?_⟩
  intro d h C hMin height t ht E hE hI he step u Λ iΛ ν iν hKL Ipos ζ k hk
  have hid {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
      slice C height t Λ E k ζ s p=∫⁻ x,scoreEnergy C t Λ ζ s x p ∂Λ.fst :=
    at_precision C height ht Λ ζ hs hp E hE hI he _ (hk p hp).1 (hk p hp).2.1 (hk p hp).2.2
  have left_le_add_two (a b c : ℝ≥0∞) : a≤a+b+c := by
    calc
      a ≤ a+b := le_add_of_nonneg_right (by positivity)
      _ ≤ a+b+c := le_add_of_nonneg_right (by positivity)
  constructor
  · have hb := hA C ((le_max_left A₀ B).trans hMin) step ht u Λ ν hKL Ipos ζ (fun _=>false)
    refine le_trans (lintegral_mono_ae ?_) hb
    filter_upwards [VisitCoefficientNativeOmegaTonelli.survival_support d step] with s hs
    apply lintegral_mono
    intro p
    dsimp only
    refine (hid hs (le_max_left 10 p)).le.trans ?_
    change (∫⁻ x,scoreEnergy C t Λ ζ s x (max 10 p) ∂Λ.fst) ≤ _+_+_
    exact left_le_add_two _ _ _
  · intro s p hs hp hEnd
    rw [hid hs hp]
    let rows : Empty→VisitTerminalNativeTail.Choice C := fun i=>Empty.elim i
    have hn : (Fintype.card Empty:ℝ)≤(C.q⁻¹)^2 := by simp [sq_nonneg]
    have hb := hB C ((le_max_right A₀ B).trans hMin) u Λ ν hKL ζ rows hn hs ht hp hEnd
    refine le_trans ?_ hb
    unfold VisitTerminalNativeTail.phaseEnergy VisitTerminalNativeTail.actualInitial
    exact left_le_add_two _ _ _

#print axioms price
#print axioms at_input
#print axioms at_precision
end
end ColdStartV13.V0806InitialObservedScore

#assert_standard_axioms ColdStartV13.V0806InitialObservedScore.price
#assert_standard_axioms ColdStartV13.V0806InitialObservedScore.at_input
#assert_standard_axioms ColdStartV13.V0806InitialObservedScore.at_precision
