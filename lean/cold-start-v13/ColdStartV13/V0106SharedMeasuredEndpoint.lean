import ColdStartV13.V0106PrefixReceiver
import ColdStartV13.V0903TimeOriginalFamily
import ColdStartV13.V0903TimeUnitEndpoint
import ColdStartV13.V0903TimeJointDomain
import ColdStartV13.V0903SelectedChart
import ColdStartV13.V0903QuantitativeTerminalMeans
import ColdStartV13.V0903QuantitativeScalarLength
import ColdStartV13.V0903SeedOriginalFullMean

/-! A single measured original endpoint for the gain/time and terminal
projection estimates. The old density is a smooth representative of the
exact charted native fill law; uniqueness removes the arbitrary choice.
For the original Gaussian entrance it is literally the constant 1 old
relative density. No terminal inequality is used in this construction. -/
namespace ColdStartV13.V0106SharedMeasuredEndpoint
open Set MeasureTheory ProbabilityTheory Real
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State vol)
open VisitTerminalAllNodeTape (B)
open VisitTerminalFullArrayPack (native)
open VisitStackAuxiliaryFullLabels (M)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitSubarrayCoordinates (spareCompletion)
open V0903TimeUnitEndpoint (unit)
open V0903TimeOriginalFamily (fill)
open VisitEdropNativeImpulseMap (chartMap)
open VisitJointPhaseWhite (Joint)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open VisitLengthDensity (law lo hi)
open RelativeDeBruijn (densityLaw)
open ScheduledComparisonLaw (phaseLaw)
open KineticLengthHistoryLaw (lengthScalarLaw)
open RandomLengthDisintegration (pastLengths)
open GaussianConvolution (smoothedPotential)
open V0903QuantitativeTerminalMeans (full)
open V0106PrefixReceiver (Hist prior n theta p)
open scoped ENNReal ContDiff
noncomputable section
variable {d : ℕ}

abbrev S (C : Data d) := State d (M C.p (n C))
abbrev E (C : Data d) := B C.p (n C) d ≃ B C.p (n C) d
def chart (C : Data d) : S C ≃ S C :=
  Classical.choose (V0903TimeOriginalFamily.all_times C)

theorem chart_native (C : Data d) : ∃ e : E C, chart C = native e :=
  (Classical.choose_spec (V0903TimeOriginalFamily.all_times C)).1

theorem chart_is_physical (C : Data d) : ⇑(chart C) = chartMap C.frame 0 0 := by
  obtain ⟨e,he⟩ := chart_native C
  exact V0903SelectedChart.actual C.frame C.p1 0 0 (chart C) e he
    ((Classical.choose_spec (V0903TimeOriginalFamily.all_times C)).2.1 0 0)

theorem chart_smooth (C : Data d) :
    ContDiff ℝ 3 (chart C) ∧ ContDiff ℝ 3 (chart C).symm :=
  ⟨(Classical.choose_spec (V0903TimeOriginalFamily.all_times C)).2.2.1.1,
   (Classical.choose_spec (V0903TimeOriginalFamily.all_times C)).2.2.1.2.1⟩

/-- The same native chart also recovers the packed equivalence's C³
regularity, by the existing linear pack/fill retraction. -/
theorem packed_smooth (C : Data d) (e : E C) (he : chart C = native e) :
    ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm := by
  let P := VisitTerminalFullArrayPack.pack C.p (n C) d
  let I := VisitTerminalFullArrayPack.fill C.p (n C) d
  have inv : P.comp I = ContinuousLinearMap.id ℝ _ :=
    VisitTerminalFullArrayPack.right_inv C.p (n C) d
  have inv' (x : B C.p (n C) d) : P (I x) = x := DFunLike.congr_fun inv x
  have ep : (fun x=>P (chart C (I x))) = (e : _ → _) := by
    funext x
    rw [he]
    change P (VisitTraceExtension.replace P I e (I x)) = e x
    rw [VisitTraceExtension.read_replace P I inv,inv']
  have ei : (fun x=>P ((chart C).symm (I x))) = (e.symm : _ → _) := by
    funext x
    rw [he]
    change P (VisitTraceExtension.replace P I e.symm (I x)) = e.symm x
    rw [VisitTraceExtension.read_replace P I inv,inv']
  exact ⟨ep ▸ P.contDiff.comp ((chart_smooth C).1.comp I.contDiff),
    ei ▸ P.contDiff.comp ((chart_smooth C).2.comp I.contDiff)⟩

def directions (C : Data d) := physicalCoeffs (unit C.p (n C))
def phase (C : Data d) (hist : Hist) (j : ℕ) := phaseLaw C.frame (n C) (theta C) hist j
def lifted (C : Data d) (hist : Hist) (j : ℕ) (s : ℝ) :=
  (fill (phase C hist j) (spareCompletion (directions C s))).map (chart C)
def observed (C : Data d) (k : Joint (Space d) → ℝ) (s : ℝ) :=
  obs (chart C) (raw k (spareCompletion (directions C s)))

private theorem exists_positive_old (C : Data d) (hist : Hist) (step : ℕ) :
    ∃ k : Joint (Space d) → ℝ, ContDiff ℝ 2 k ∧ (∀z,0<k z) ∧
      ∀s∈Icc (0:ℝ) (1/16), lifted C hist (step+1) s =
        densityLaw (vol d (M C.p (n C))) (observed C k s) := by
  obtain ⟨k,ck,pk,_,h⟩ :=
    (Classical.choose_spec (V0903TimeOriginalFamily.all_times C)).2.2.2
      hist step (unit C.p (n C))
  exact ⟨k,ck,pk,fun s hs => ((h s hs).2.2.2.1.self_of_nhds).1⟩

def positiveOld (C : Data d) (hist : Hist) (step : ℕ) : Joint (Space d) → ℝ :=
  Classical.choose (exists_positive_old C hist step)

theorem positiveOld_spec (C : Data d) (hist : Hist) (step : ℕ) :
    ContDiff ℝ 2 (positiveOld C hist step) ∧ (∀z,0<positiveOld C hist step z) ∧
      ∀s∈Icc (0:ℝ) (1/16), lifted C hist (step+1) s =
        densityLaw (vol d (M C.p (n C))) (observed C (positiveOld C hist step) s) :=
  Classical.choose_spec (exists_positive_old C hist step)

def old (C : Data d) (hist : Hist) : ℕ → Joint (Space d) → ℝ
  | 0 => fun _ => 1
  | step+1 => positiveOld C hist step

def shiftedTarget (C : Data d) := smoothedPotential (prior C) (sqrt (1-(1/2:ℝ)^2))

def fullPair (C : Data d) (hist : Hist) (j : ℕ) (s : ℝ) : ℝ :=
  full C.L (lifted C hist j s) (observed C (old C hist j) s) (shiftedTarget C) (directions C s)

def delta (C : Data d) (hist : Hist) (j : ℕ) : ℝ :=
  (∫s,fullPair C hist j s ∂lengthScalarLaw) - p C j (pastLengths j hist)

/-- The actual fixed scalar law is supported in the open interval. Thus
the uniqueness proof below never introduces an endpoint regularity premise. -/
theorem length_interior (d step : ℕ) : ∀ᵐ s ∂lengthScalarLaw, s ∈ Ioo lo hi := by
  rw [←V0903QuantitativeScalarLength.actual d step]
  exact V0903TimeJointDomain.length_support d step

/-- Exact match with the full endpoint witness in the original terminal
projection statement, not merely equality of probabilities in TV. -/
theorem positive_match (C : Data d) (hist : Hist) (step : ℕ) (e : E C)
    (he : ⇑(native e) = chartMap C.frame 0 0)
    (k : Joint (Space d) → ℝ) (ck : ContDiff ℝ 2 k) (pk : ∀z,0<k z)
    (hD : ∀s∈Ioo lo hi, (fill (phase C hist (step+1)) (spareCompletion (directions C s))).map (native e) =
      densityLaw (vol d (M C.p (n C))) (obs (native e) (raw k (spareCompletion (directions C s))))) :
    ∀ᵐ s ∂lengthScalarLaw, fullPair C hist (step+1) s =
      full C.L ((fill (phase C hist (step+1)) (spareCompletion (directions C s))).map (native e))
        (obs (native e) (raw k (spareCompletion (directions C s))))
        (shiftedTarget C) (directions C s) := by
  have hC : native e = chart C :=
    Equiv.ext fun z => congrFun (he.trans (chart_is_physical C).symm) z
  filter_upwards [length_interior d step] with s hs
  have hs' : s ∈ Icc (0:ℝ) (1/16) := by
    have h0 : 0≤lo := by norm_num [lo]
    exact ⟨h0.trans hs.1.le,hs.2.le⟩
  let v := spareCompletion (directions C s)
  let a := positiveOld C hist step
  have ea := positiveOld_spec C hist step
  have ed : densityLaw (vol d (M C.p (n C))) (observed C k s) =
      densityLaw (vol d (M C.p (n C))) (observed C a s) := by
    have hd := hD s hs
    rw [hC] at hd
    exact hd.symm.trans (ea.2.2 s hs')
  let : (vol d (M C.p (n C))).IsAddHaarMeasure := by unfold vol; infer_instance
  obtain ⟨_,ca,pa⟩ := VisitFullArrayChart.positive_C2_density_of_chart (vol d (M C.p (n C))) (chart C)
    (chart_smooth C).1 (chart_smooth C).2 _ (VisitAmbientGainPDE.raw_jets a ea.1 ea.2.1 v).1
      (VisitAmbientGainPDE.raw_jets a ea.1 ea.2.1 v).2
  have ef := V0903QuantitativeTerminalMeans.coincide (chart C)
    (chart_smooth C).1 (chart_smooth C).2 k ck pk v (observed C a s) ca.continuous pa ed
  unfold fullPair
  rw [hC]
  change full C.L (lifted C hist (step+1) s) (observed C a s) _ _ =
    full C.L (lifted C hist (step+1) s) (observed C k s) _ _
  exact congrArg (fun f => full C.L (lifted C hist (step+1) s) f (shiftedTarget C) (directions C s)) ef.symm

/-- On the true Gaussian seed branch nothing needs to be inferred from
the positive-history donor: both canonical full and current pairs vanish. -/
theorem delta_zero (C : Data d) (hist : Hist) : delta C hist 0 = 0 := by
  obtain ⟨e,he⟩ := chart_native C
  obtain ⟨de,di⟩ := packed_smooth C e he
  have hFull (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) : fullPair C hist 0 s = 0 := by
    unfold fullPair lifted observed
    rw [he]
    exact V0903SeedOriginalFullMean.actual C.p1 e de di (unit C.p (n C)) hs C.L (shiftedTarget C)
  have hNow : p C 0 (pastLengths 0 hist)=0 :=
    V0903OriginalSeedZero.now_zero C.frame (n C) (theta C) C.L
      (by exact_mod_cast C.pars.2.2) (pastLengths 0 hist) _
  rw [delta,(V0903SeedOriginalFullMean.integrated hFull).2,hNow,sub_zero]

end
end ColdStartV13.V0106SharedMeasuredEndpoint
#assert_standard_axioms ColdStartV13.V0106SharedMeasuredEndpoint.positive_match
#assert_standard_axioms ColdStartV13.V0106SharedMeasuredEndpoint.delta_zero
