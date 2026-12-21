import ColdStartV13.V0106RateFubini
import ColdStartV13.VisitEdropStaticRateCore
import ColdStartV13.VisitEdropLocalNativeFibreEquality
import ColdStartV13.VisitImpulseClockCharges
import ColdStartV13.VisitImpulseNativeAvLengthSupport

/-! The signed local p_A bill is averaged on the production parameter law.
The absolute value is taken only after adding all addresses and after
integrating the physical clock. -/
namespace ColdStartV13.V0106LocalPrice
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitImpulseNativeTrueAvSource ColdStartV13.VisitImpulseLocalClockSelectedSum
open ColdStartV13.OuterTableColumns ColdStartV13.VisitInitialLengthAvPrimitive
open ColdStartV13.ExponentialSquareMoment
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "τ" => volume.restrict (Ioc (0:ℝ) 1)

private theorem parameter_lintegral (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (step : ℕ) (F : Param d → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂parameters C step Λ) =
      ∫⁻ s,∫⁻ x,∫⁻ p, F ((s,x),p) ∂bracketMeasure C.L ∂Λ.fst ∂VisitLengthDensity.law d step := by
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  unfold parameters
  rw [lintegral_prod _ hF.aemeasurable,lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]

private theorem clock_choice (C : Data d) (t : ℝ) : VisitEdropLocalNativeCovector.u C t =
    VisitImpulseLocalEntropyInputBridge.clockChoice C t := by
  funext i a
  apply Subtype.ext
  change max 0 (min 1 t)=max 0 (min t 1)
  rw [min_comm]

/-- Identification is pointwise and needs *no* choice of kernel versions. -/
theorem input_mean (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    (t s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (x : X) (p : ℝ) :
    VisitEdropLocalNativeMeans.mean C Λ ζ (VisitEdropLocalNativePayoffBorel.input C Λ i a ζ)
      (t,((s,x),p)) =
      ∫ y, VisitImpulseLocalEntropyInputBridge.payoff C (Λ.condKernel x) x i a ζ s (max 10 p) t y
        ∂VisitImpulseNativeTypedCovector.law C (Λ.condKernel x) ζ s (max 10 p) := by
  let z : Param d := ((s,x),p)
  unfold VisitEdropLocalNativeMeans.mean
  change (∫ y, VisitEdropLocalNativePayoffBorel.input C Λ i a ζ (t,(z,y)) ∂tape C Λ ζ z)=_
  rw [tape_apply,sRead_eq z hs]
  apply integral_congr_ae
  filter_upwards with y
  unfold VisitEdropLocalNativePayoffBorel.input
  rw [VisitEdropLocalNativeCovector.covector_eq C Λ i a ζ (z,y),
    ← VisitEdropLocalNativePayoffBorel.delta_eq C Λ i a ζ (t,(z,y))]
  simp only [z,sRead_eq ((s,x),p) hs,pRead,VisitImpulseLocalEntropyInputBridge.payoff,
    clock_choice]

/-- The integrated Borel lag majorant is exactly the manuscript's local lag
charge, not a new iterated integral over an unrelated measure. -/
theorem lag_price (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (step : ℕ) :
    (∫⁻ z, ∑ j : Selected C,VisitEdropLocalNativeMeans.cross C Λ j.1 j.2
      (VisitImpulseClockEstimates.physical C) z ∂(Measure.prod τ (parameters C step Λ))) =
      VisitImpulseClockEstimates.localLag C step Λ := by
  classical
  let ζ := VisitImpulseClockEstimates.physical C
  let L := fun (j : Selected C) => VisitEdropLocalNativeMeans.cross C Λ j.1 j.2 ζ
  have hm (j : Selected C) : Measurable (L j) :=
    VisitEdropLocalNativeMeans.cross_measurable C Λ j.1 j.2 ζ
  change (∫⁻ z,∑ j,L j z ∂(Measure.prod τ (parameters C step Λ)))=_
  rw [lintegral_prod _ ((Finset.measurable_fun_sum _ (fun j _ => hm j))).aemeasurable]
  unfold VisitImpulseClockEstimates.localLag
  apply lintegral_congr
  intro t
  have hm' (j : Selected C) : Measurable (fun z=>L j (t,z)) :=
    (hm j).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_finsetSum _ (fun j _ => hm' j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [parameter_lintegral C Λ step _ (hm' j)]
  apply lintegral_congr_ae
  filter_upwards [length_support d step] with s hs
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro p
  change VisitEdropLocalNativeMeans.cross C Λ j.1 j.2 ζ (t,((s,x),p))=_
  rw [VisitEdropLocalNativeMeans.cross_eq C Λ j.1 j.2 ζ t s hs x p, clock_choice]
  rfl

/-- Lift the physical interval, precision bracket and finite-KL position
support through precisely the projections used by the nested product law. -/
private theorem support (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X)) ≠ ⊤) (step : ℕ) :
    ∀ᵐ z ∂(Measure.prod τ (parameters C step Λ)), z.1∈Ioo (0:ℝ) 1 ∧
      z.2.1.1∈Ioc (0:ℝ) (1/16) ∧
      klDiv (Λ.condKernel z.2.1.2) (stdGaussian X)≠⊤ ∧
      z.2.2∈Ioc (10:ℝ) (VisitPrecisionAverage.endPoint C.L) := by
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let σ := VisitLengthDensity.law d step
  let π := bracketMeasure (C.L:ℝ)
  let P := (σ.prod Λ.fst).prod π
  have ht : ∀ᵐ t ∂τ, t∈Ioo (0:ℝ) 1 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  have hs : ∀ᵐ z ∂σ.prod Λ.fst,z.1∈Ioc (0:ℝ) (1/16) :=
    Measure.quasiMeasurePreserving_fst.ae (VisitImpulseNativeAvLengthSupport.length_positive d step)
  have hx : ∀ᵐ z ∂σ.prod Λ.fst,klDiv (Λ.condKernel z.2) (stdGaussian X)≠⊤ :=
    Measure.quasiMeasurePreserving_snd.ae (VisitCoefficientOmegaResidual.fibre_finite Λ ν hKL)
  have hSX : ∀ᵐ z ∂P, z.1.1∈Ioc (0:ℝ) (1/16) ∧ klDiv (Λ.condKernel z.1.2) (stdGaussian X)≠⊤ :=
    Measure.quasiMeasurePreserving_fst.ae (hs.and hx)
  have hp : ∀ᵐ z ∂P,z.2∈Ioc (10:ℝ) (VisitPrecisionAverage.endPoint C.L) :=
    Measure.quasiMeasurePreserving_snd.ae (VisitCoefficientOmegaResidual.supportP C)
  have hgood : ∀ᵐ z ∂(Measure.prod τ P), (z.2.1.1∈Ioc (0:ℝ) (1/16) ∧
      klDiv (Λ.condKernel z.2.1.2) (stdGaussian X)≠⊤) ∧
      z.2.2∈Ioc (10:ℝ) (VisitPrecisionAverage.endPoint C.L) :=
    Measure.quasiMeasurePreserving_snd.ae (hSX.and hp)
  have ht' : ∀ᵐ z ∂(Measure.prod τ P), z.1∈Ioo (0:ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae ht
  filter_upwards [ht',hgood] with z ht hz
  exact ⟨ht,hz.1.1,hz.1.2,hz.2⟩

/-- Positive and negative clock integrations are added before the absolute
value. This is an identity of the directly observed native mean. -/
theorem signed_price (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (step : ℕ) :
    let ζ := VisitImpulseClockEstimates.physical C
    let S := fun j : Selected C => VisitEdropLocalNativeMeans.mean C Λ ζ
      (VisitEdropLocalNativePayoffBorel.input C Λ j.1 j.2 ζ)
    (∫ z, |∑ j : Selected C,∫ t,S j (t,z) ∂τ| ∂parameters C step Λ)=
      (VisitImpulseClockEstimates.localSigned C step Λ).toReal := by
  intro ζ S
  let G := fun z : Param d => ∑ j : Selected C,∫ t,S j (t,z) ∂τ
  have hS (j : Selected C) : Measurable (S j) :=
    VisitEdropLocalNativeMeans.mean_measurable C Λ ζ _
      (VisitEdropLocalNativePayoffBorel.joint C Λ j.1 j.2 ζ).1
  have hG : Measurable G := Finset.measurable_fun_sum _ (fun j _ =>
    (hS j).stronglyMeasurable.integral_prod_left'.measurable)
  let F := fun z : Param d => ENNReal.ofReal |G z|
  have hF : Measurable F := by simpa only [F,←Real.norm_eq_abs] using hG.norm.ennreal_ofReal
  have hprice : (∫⁻ z,F z ∂parameters C step Λ) = VisitImpulseClockEstimates.localSigned C step Λ := by
    rw [parameter_lintegral C Λ step F hF]
    unfold VisitImpulseClockEstimates.localSigned VisitInitialEntropyActualAverage.actualAvg
    apply lintegral_congr_ae
    filter_upwards [length_support d step] with s hs
    apply lintegral_congr
    intro x
    apply lintegral_congr
    intro p
    apply congrArg (fun v : ℝ => ENNReal.ofReal |v|)
    unfold G VisitImpulseLocalEntropyInputSelected.tested
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    exact ae_of_all _ (fun t => input_mean C Λ j.1 j.2 ζ t s hs x p)
  rw [← hprice,← integral_toReal hF.aemeasurable (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact ae_of_all _ (fun z => (ENNReal.toReal_ofReal (abs_nonneg (G z))).symm)

/-- The genuine signed production rate is bounded by precisely the two
physical clock charges, using the existing native field price to establish
the domain of the fibrewise integration-by-parts identity. -/
theorem local_rate_le : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d) (_hA : Amin≤C.A)
    (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ] (_hΛ : HasMoment Λ)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (_hKL : klDiv Λ (ν.prod (stdGaussian (Space d))) ≠ ⊤)
    (step : ℕ) (_hLag : VisitImpulseClockEstimates.localLag C step Λ ≠ ⊤),
    VisitEdropStaticRateCompactor.localTotal C step Λ ≤
      (VisitImpulseClockEstimates.localSigned C step Λ).toReal+
      (VisitImpulseClockEstimates.localLag C step Λ).toReal := by
  classical
  obtain ⟨Amin,HA⟩ := VisitImpulseNativeHhatOriginPrice.origin
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ hΛ ν _ hKL step hLag
  let ζ := VisitImpulseClockEstimates.physical C
  let P := parameters C step Λ
  let R := fun j : Selected C => VisitEdropLocalRateMean.mean C Λ j.1 j.2 ζ
  let S := fun j : Selected C => VisitEdropLocalNativeMeans.mean C Λ ζ
    (VisitEdropLocalNativePayoffBorel.input C Λ j.1 j.2 ζ)
  let B := fun j : Selected C => VisitEdropLocalNativeMeans.mean C Λ ζ
    (VisitEdropLocalNativePayoffBorel.lagTerm C Λ j.1 j.2 ζ)
  let L := fun j : Selected C => VisitEdropLocalNativeMeans.cross C Λ j.1 j.2 ζ
  have hS (j : Selected C) : Measurable (S j) :=
    VisitEdropLocalNativeMeans.mean_measurable C Λ ζ _ (VisitEdropLocalNativePayoffBorel.joint C Λ j.1 j.2 ζ).1
  have hB (j : Selected C) : Measurable (B j) :=
    VisitEdropLocalNativeMeans.mean_measurable C Λ ζ _ (VisitEdropLocalNativePayoffBorel.joint C Λ j.1 j.2 ζ).2
  have hL (j : Selected C) : Measurable (L j) := VisitEdropLocalNativeMeans.cross_measurable C Λ j.1 j.2 ζ
  have hLF : (∫⁻ z,∑ j,L j z ∂(Measure.prod τ P))≠⊤ := (lag_price C Λ step).trans_ne hLag
  have hSplit (j : Selected C) : R j =ᵐ[Measure.prod τ P] fun z=>S j z+B j z := by
    have hfin : (∫⁻ z,L j z ∂(Measure.prod τ P)) ≠ ⊤ := ne_top_of_le_ne_top hLF
      (lintegral_mono fun z => Finset.single_le_sum (fun k _=>(show 0 ≤ L k z from bot_le)) (Finset.mem_univ j))
    filter_upwards [support C Λ ν hKL step, ae_lt_top (hL j) hfin] with z hz hcross
    rcases z with ⟨t,⟨⟨s,x⟩,p⟩⟩
    obtain ⟨ht,hs,hx,hp⟩ := hz
    let u := VisitEdropLocalNativeCovector.u C t
    have ht₀ : (0:ℝ)∈Icc (0:ℝ) (1/2) := by norm_num
    have hE := VisitImpulseNativeHhatFibreWindow.energy C ht₀ u Λ x hx j.1 j.2 ζ hs hp.1.le
      (by linarith only [hp.2]) false .lag
    have h0 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (HA C hA Λ x ht₀ u j.1 j.2 ζ .lag hs hp.1.le)
    have hD := VisitTerminalCrudeBill.finiteL C (.lag : VisitCoefficientLocalBarePoint.Field)
    have hFin := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by norm_num) h0,ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hD) hx⟩) hE
    change VisitEdropLocalRateMean.mean C Λ j.1 j.2 ζ (t,((s,x),p))=_
    rw [VisitEdropLocalRateMean.mean_eq C Λ j.1 j.2 ζ _ ⟨ht.1.le,ht.2.le⟩]
    apply VisitEdropLocalNativeFibreEquality.actual C Λ x j.1 j.2 ζ ht ⟨hs.1.le,hs.2⟩ hx _ hcross.ne
    rwa [max_eq_right hp.1.le]
  have hh := (V0106RateFubini.signed_rate_sum τ P R S B L
    (fun j => (VisitEdropLocalRateMean.actual C Λ hΛ step j.1 j.2 ζ).2) hS hB hL hSplit
    (fun j => ae_of_all _ (VisitEdropLocalNativeMeans.lag_mean_bound C Λ j.1 j.2 ζ)) hLF).2
  change (∑ j,∫ z,R j z ∂(Measure.prod τ P))≤_
  calc
    _ ≤ _ := hh
    _ = _ := congrArg₂ (·+·) (signed_price C Λ step) (congrArg ENNReal.toReal (lag_price C Λ step))

end
end ColdStartV13.V0106LocalPrice

#assert_standard_axioms ColdStartV13.V0106LocalPrice.local_rate_le
