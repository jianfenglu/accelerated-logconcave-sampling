import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainB2SelectedOmega
import ColdStartV13.V0808CanonicalOldLikelihood
import ColdStartV13.V0808GainSquareBills
import ColdStartV13.VisitLengthDensity

/-! Original all-address selected B2 sampled-length Av. The tested
frozen derivative, normalized raw read, compact observed law, and τ/r
weights remain on one exact E throughout. Use the native history majorant
to apply the low-length tail without an extra moment premise. -/
namespace ColdStartV13.V0808GainB2SelectedAv
open Set Filter MeasureTheory InformationTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ColdStartV13.ComparisonPhysicalDraws (frozenImpulse)
open ColdStartV13.ComparisonMomentStep (beforeNoiseLaw)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N slot)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff (readMark markRow)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitNativeChronologicalBridge (dArray)
open ColdStartV13.VisitTerminalAllNodeTape (B)
open ColdStartV13.VisitTerminalFullArrayPack (native pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius bounds)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitCoefficientWeightedTable (weighted initial_meas billRows history)
open ColdStartV13.VisitCoefficientIntegratedTable (hist)
open ColdStartV13.VisitCoefficientOmegaPrice (table)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitTerminalCharts (clip clip_eq)
open ColdStartV13.VisitLengthDensity (law hi sample_measurable)
open ColdStartV13.VisitGaussianDirection (sampleLength_small)
open ColdStartV13.VisitGaussianSupply (readScalar)
open ColdStartV13.V0808GainB2IntegratedGeometry (cost spare)
open ColdStartV13.V0808GainB2Pointwise (Certificate)
open scoped ENNReal ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 900000
variable {d h : ℕ}
local notation "X" => Space d

/-- Disintegrated bracket at genuine fixed length. Measurability is
inherited from the material table before either marginal is taken. -/
theorem hist_meas (D : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : D.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction D.p D.H) :
    Measurable (fun s=>hist D t u Λ ζ (clip (1/16) s)) := by
  let : SFinite (bracketMeasure (D.L:ℝ)) := by unfold bracketMeasure; infer_instance
  have hh := initial_meas D ht u Λ (fun v : (ℝ×X)×ℝ=>v.1.2)
    (measurable_snd.comp measurable_fst) ζ (fun v=>v.1.1) Prod.snd
    (measurable_fst.comp measurable_fst) measurable_snd
  exact (hh.lintegral_prod_right' (ν:=bracketMeasure D.L)).lintegral_prod_right' (ν:=Λ.fst)

/-- Fixed-length Tonelli exchange uses the same clipped precision on
both sides, including the native bracket density. -/
theorem ordered_hist (D : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : D.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction D.p D.H)
    {s : ℝ} (hs : s∈Icc 0 (1/16)) :
    (∫⁻ p,∫⁻ x,billRows D t u (Λ.condKernel x) x ζ s (max 10 p)
      ∂Λ.fst ∂bracketMeasure D.L)=hist D t u Λ ζ s := by
  let : SFinite (bracketMeasure (D.L:ℝ)) := by unfold bracketMeasure; infer_instance
  have hm := initial_meas D ht u Λ (Prod.fst : X×ℝ→X) measurable_fst ζ
    (fun _=>s) Prod.snd measurable_const measurable_snd
  let f : X×ℝ→ℝ≥0∞ := fun v=>
    billRows D t u (Λ.condKernel v.1) v.1 ζ s (max 10 v.2)
  have hf : Measurable f := by
    simpa only [f,clip_eq hs] using hm
  have hpx := lintegral_prod_symm (μ:=Λ.fst) (ν:=bracketMeasure D.L) f hf.aemeasurable
  have hxp := lintegral_prod (μ:=Λ.fst) (ν:=bracketMeasure D.L) f hf.aemeasurable
  exact hpx.symm.trans hxp

/-- Pointwise in the physical length, the very same cost as in
IntegratedGeometry.survival is bounded by the retained-table history.
No assertion about the signed mixed term is made. -/
theorem fixed_length {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X)
    (D : Data d) (H : D.H=h+1) (E : State d (M D.p h)≃State d (M D.p h))
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hPos : ∀ y : State d (M D.p h),(E y).1=y.1) (hB2 : Certificate D H E)
    {t τ : ℝ} (ht : t∈Icc 0 (1/2)) (hτ : τ^2≤1) (u : D.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction D.p D.H)
    (k : ℝ→Joint X→ℝ) (hk : ∀p,10≤p→ContDiff ℝ 2 (k p))
    (hkP : ∀p,10≤p→∀ z,0<k p z)
    (hLaw : ∀p,10≤p→(momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p))
    (v : ℝ→Fin (M D.p h)→ℝ) (hv : ∀p,10≤p→∑i,(v p i)^2≤4)
    {s : ℝ} (hs' : s∈Icc (0:ℝ) (1/16)) :
    let sr : Fin (M D.p h)→ℝ := physicalRadius D.q
    let hs := fun j=>(bounds D.frame j).1.ne'
    let R := (scale (d:=d) sr hs).toContinuousLinearMap
    let C := fun p=>cost basis E R (v p) (column (H ▸ ζ : Reduction D.p (h+1)) s p)
      (k p) τ (spare D ζ s p) p
    (∫⁻ p,∫⁻ y,C (max 10 p) y ∂observed Λ ζ s (max 10 p) H E
      ∂bracketMeasure D.L)≤ENNReal.ofReal (D.q⁻¹^100*D.a)*hist D t u Λ ζ s := by
  intro sr hs R C
  let P := ENNReal.ofReal (D.q⁻¹^100*D.a)
  have hP : P≠⊤ := ENNReal.ofReal_ne_top
  have hpnt (p : ℝ) (hp : 10≤p) :
      (∫⁻ y,C p y ∂observed Λ ζ s p H E)≤
        P*(∫⁻ x,billRows D t u (Λ.condKernel x) x ζ s p ∂Λ.fst) := by
    obtain ⟨hM,hPnt⟩ := V0808GainB2SelectedOmega.exact_sample
      basis D H E hE hI hPos hB2 ht hτ u Λ ζ hs' hp
      (k p) (hk p hp) (hkP p hp) (hLaw p hp) (v p) (hv p hp)
    exact VisitStackAuxiliaryFixedLengthOmegaW.at_length D H ht u Λ ζ hs' hp E
      hE.continuous.measurable P hP (C p) hM hPnt
  calc
    _ ≤ ∫⁻ p,P*(∫⁻ x,billRows D t u (Λ.condKernel x) x ζ s (max 10 p) ∂Λ.fst)
          ∂bracketMeasure D.L := lintegral_mono (fun p=>hpnt _ (le_max_left _ _))
    _ = P*hist D t u Λ ζ s := by
      rw [lintegral_const_mul' P _ hP,ordered_hist D ht u Λ ζ hs']

/-- The Av cutoff uses the same native history both on the main survival
part and on the true density tail. The rough table is never substituted
for the underlying observed distribution. -/
theorem majorant_av (D : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : D.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction D.p D.H) :
    (∫⁻ s,ENNReal.ofReal (D.q⁻¹^100*D.a)*hist D t u Λ ζ (clip (1/16) s) ∂law d step)
      ≤V0808GainSquareBills.A D*ENNReal.ofReal D.a*V0808GainAvTail.bill D step Λ ν Ipos := by
  let q := D.q⁻¹
  let B := ENNReal.ofReal (q^100*D.a)
  let R := Data.excess Λ ν
  let T := V0808GainAvTail.bill D step Λ ν Ipos
  let F := fun s=>B*hist D t u Λ ζ (clip (1/16) s)
  let Ω := ClockSurvivalTablePrice.survivalMeasure d step
  have hq₁ : 1≤q := (by norm_num : (1:ℝ)≤2).trans (V0808GainTailNumerics.two_le D)
  have hq₀ : 0≤q := zero_le_one.trans hq₁
  have hF : Measurable F := measurable_const.mul (hist_meas D ht u Λ ζ)
  have hPoint (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) :
      F s≤B*table D ht u Λ ζ s := by
    dsimp only [F]
    rw [clip_eq hs]
    exact mul_le_mul' le_rfl (history D ht u Λ ζ hs)
  have hΩ : (∫⁻ s,F s ∂Ω)≤V0808GainSquareBills.P D*ENNReal.ofReal D.a*T := by
    calc
      _ ≤ ∫⁻ s,B*table D ht u Λ ζ s ∂Ω :=
        lintegral_mono_ae ((VisitCoefficientNativeOmegaTonelli.survival_support d step).mono hPoint)
      _ = B*(∫⁻ s,table D ht u Λ ζ s ∂Ω) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ B*(Data.pricePolynomial q*T) :=
        mul_le_mul' le_rfl (D.eq_table_price step ht u Λ ν hKL ζ Ipos)
      _ = (ENNReal.ofReal (q^100)*Data.pricePolynomial q)*ENNReal.ofReal D.a*T := by
        rw [show B=ENNReal.ofReal (q^100)*ENNReal.ofReal D.a from ENNReal.ofReal_mul (pow_nonneg hq₀ _)]
        ring
      _ ≤ _ := mul_le_mul' (mul_le_mul' (self_le_add_right _ _) le_rfl) le_rfl
  have hTail : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),F s≤ENNReal.ofReal (q^660)*(1+R) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hb : B≤ENNReal.ofReal (q^100) :=
      ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (pow_nonneg hq₀ _) D.pars.2.1)
    calc
      _≤B*table D ht u Λ ζ s := hPoint s ⟨hs.1.le,hs.2.le⟩
      _≤ENNReal.ofReal (q^100)*(ENNReal.ofReal (q^60)*R) :=
        mul_le_mul' hb (V0808GainTableRough.actual D ht u Λ ν hKL ζ s)
      _=ENNReal.ofReal (q^160)*R := by
        rw [←mul_assoc,←ENNReal.ofReal_mul (pow_nonneg hq₀ _),←pow_add]
      _≤_ := mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hq₁ (by decide))) (self_le_add_left _ _)
  exact V0808GainAvTail.actual D step Λ ν Ipos (V0808GainSquareBills.P D)
    (ENNReal.ofReal D.a) le_rfl F hF hΩ hTail

/-- The original length support uses the literal map of the two
sampled Gaussian scalars, without importing the unrelated length FTC. -/
private theorem sampled_support (d step : ℕ) :
    ∀ᵐ s ∂law d step,s∈Icc (0:ℝ) (1/16) := by
  have hRaw : ∀ᵐ seed ∂VisitGaussianSupply.baseMeasure d,
      VisitLengthDensity.sample step seed∈Icc (0:ℝ) (1/16) := by
    exact ae_of_all _ (fun seed=>sampleLength_small (readScalar seed step 0) (readScalar seed step 1))
  exact (ae_map_iff (μ:=VisitGaussianSupply.baseMeasure d)
    (p:=fun s : ℝ=>s∈Icc (0:ℝ) (1/16))
    (sample_measurable (d:=d) step).aemeasurable measurableSet_Icc).2 hRaw

/-- Literal sampled-length Av of the selected B2 derivative contribution.
The field may vary with the original coefficient interpolation; at each
length and precision only its original unit-scale squared-column bound
is used. The result is not the B2 affine second factor or mixed integral. -/
theorem sampled {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X)
    (D : Data d) (H : D.H=h+1) (E : State d (M D.p h)≃State d (M D.p h))
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hPos : ∀ y : State d (M D.p h),(E y).1=y.1) (hB2 : Certificate D H E)
    (step : ℕ) {t τ : ℝ} (ht : t∈Icc 0 (1/2)) (hτ : τ^2≤1) (u : D.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction D.p D.H)
    (k : ℝ→Joint X→ℝ) (hk : ∀p,10≤p→ContDiff ℝ 2 (k p))
    (hkP : ∀p,10≤p→∀ z,0<k p z)
    (hLaw : ∀p,10≤p→(momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p))
    (v : ℝ→ℝ→Fin (M D.p h)→ℝ)
    (hv : ∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→∑i,(v s p i)^2≤4) :
    let sr : Fin (M D.p h)→ℝ := physicalRadius D.q
    let hs := fun j=>(bounds D.frame j).1.ne'
    let R := (scale (d:=d) sr hs).toContinuousLinearMap
    let C := fun s p=>cost basis E R (v s p) (column (H ▸ ζ : Reduction D.p (h+1)) s p)
      (k p) τ (spare D ζ s p) p
    (∫⁻ s,∫⁻ p,∫⁻ y,C s (max 10 p) y ∂observed Λ ζ s (max 10 p) H E
      ∂bracketMeasure D.L ∂law d step)≤
      V0808GainSquareBills.A D*ENNReal.ofReal D.a*V0808GainAvTail.bill D step Λ ν Ipos := by
  intro sr hs R C
  refine le_trans ?_ (majorant_av D step ht u Λ ν hKL Ipos ζ)
  apply lintegral_mono_ae
  filter_upwards [sampled_support d step] with s hs'
  rw [clip_eq hs']
  exact fixed_length basis D H E hE hI hPos hB2 ht hτ u Λ ζ k hk hkP hLaw
    (v s) (hv s hs') hs'


/-- Pin the finite-precision likelihood to the original scheduled old
phase. There is no free density choice among the Av inputs. -/
def oldLikelihood (D : Data d) (depth : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) : ℝ→Joint X→ℝ :=
  let b := length (history step).1 (history step).2
  let P := beforeNoiseLaw (phaseLaw D.frame depth ξ history step) (baseLaw D.p (depth+1) d) b
    (frozenImpulse D.frame depth (history step).1 (history step).2)
  V0808CanonicalOldLikelihood.canonical P b ξ

/-- Genuine scheduled-phase sampled Av, on the same exact address chart
used in the signed fibre. This is still specifically the augmented B2
weighted square, rather than an assertion that the signed term is priced. -/
theorem scheduled {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X)
    (D : Data d) (H : D.H=h+1) (E : State d (M D.p h)≃State d (M D.p h))
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hPos : ∀ y : State d (M D.p h),(E y).1=y.1) (hB2 : Certificate D H E)
    (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (step : ℕ)
    {t τ : ℝ} (ht : t∈Icc 0 (1/2)) (hτ : τ^2≤1) (u : D.ClockChoice)
    (ν : Measure X) [IsProbabilityMeasure ν] (Ipos : ℝ≥0∞) (ζ : Reduction D.p D.H)
    (v : ℝ→ℝ→Fin (M D.p h)→ℝ)
    (hv : ∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→∑i,(v s p i)^2≤4) :
    let Λ := phaseLaw D.frame depth ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame depth ξ history (step+1)).1
    let k := oldLikelihood D depth ξ history step
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    let sr : Fin (M D.p h)→ℝ := physicalRadius D.q
    let hs := fun j=>(bounds D.frame j).1.ne'
    let R := (scale (d:=d) sr hs).toContinuousLinearMap
    let C := fun s p=>cost basis E R (v s p) (column (H ▸ ζ : Reduction D.p (h+1)) s p)
      (k p) τ (spare D ζ s p) p
    (∫⁻ s,∫⁻ p,∫⁻ y,C s (max 10 p) y ∂observed Λ ζ s (max 10 p) H E
      ∂bracketMeasure D.L ∂law d step)≤
      V0808GainSquareBills.A D*ENNReal.ofReal D.a*V0808GainAvTail.bill D step Λ ν Ipos := by
  intro Λ k hKL sr hs R C
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame depth ξ history (step+1)).1
  have hK : ∀ p≥10, ContDiff ℝ 2 (k p) ∧ (∀y,0<k p y) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p) :=
    (V0808CanonicalOldLikelihood.actual D.frame depth hξ history step).2
  exact sampled basis D H E hE hI hPos hB2 step ht hτ u Λ ν hKL Ipos ζ k
    (fun p hp=>(hK p hp).1) (fun p hp=>(hK p hp).2.1) (fun p hp=>(hK p hp).2.2) v hv

#assert_standard_axioms ColdStartV13.V0808GainB2SelectedAv.scheduled
#print axioms ColdStartV13.V0808GainB2SelectedAv.scheduled
#assert_standard_axioms ColdStartV13.V0808GainB2SelectedAv.hist_meas
#assert_standard_axioms ColdStartV13.V0808GainB2SelectedAv.ordered_hist
#assert_standard_axioms ColdStartV13.V0808GainB2SelectedAv.fixed_length
#assert_standard_axioms ColdStartV13.V0808GainB2SelectedAv.majorant_av
#assert_standard_axioms ColdStartV13.V0808GainB2SelectedAv.sampled
end
end ColdStartV13.V0808GainB2SelectedAv
