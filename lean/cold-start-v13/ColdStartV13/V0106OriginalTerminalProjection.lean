import ColdStartV13.V0903OriginalProjectionAll
import ColdStartV13.V0106SharedMeasuredEndpoint
import ColdStartV13.V0106EndToEndReceiver
import ColdStartV13.V0106SourceHeat

/-! The original all-history terminal projection as the shared V01.06
endpoint port. The independent gain/time estimate is not used here. -/
namespace ColdStartV13.V0106OriginalTerminalProjection
open Set MeasureTheory ProbabilityTheory
open GibbsCurvature (gibbs)
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (vol)
open VisitTerminalFullArrayPack (native)
open VisitEdropNativeImpulseMap (chartMap)
open VisitSubarrayCoordinates (spareCompletion)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open VisitJointPhaseWhite (Joint)
open V0903TimeOriginalFamily (fill)
open V0903TimeUnitEndpoint (unit)
open V0903QuantitativeTerminalMeans (full)
open V0903QuantitativeRefresh (after)
open KineticLengthHistoryLaw (lengthScalarLaw)
open RandomLengthDisintegration (pastLengths)
open ComparisonEntropySchedule
open KineticActualHistoryAveraging
open RelativeDeBruijn (densityLaw)
open VisitLengthDensity (lo hi)
open V0106PrefixReceiver
open V0106EndToEndReceiver (ReadsOf PricesOf TerminalProjection)
open V0106SharedMeasuredEndpoint (E phase directions shiftedTarget fullPair delta)
open scoped ENNReal ContDiff
noncomputable section

/-- Fix only the shared terminal endpoint. The independent native root
and force readbacks are preserved byte-for-byte in the `Reads` fields. -/
def reads (W : ReadsOf) : ReadsOf := fun C => { W C with Δ := delta C }

/-- Only the length and projection q prices are supplied by V09.03.
The independent gain/time price remains a value in the shared record. -/
def prices (B₀ : ℕ) (gainTime : ∀ {d : ℕ}, Data d → ℝ) : PricesOf := fun C =>
  { length := V0903OriginalProjectionAll.polynomialL B₀ C.L
    q := V0903OriginalProjectionAll.polynomialQ B₀ C.q
    gainTime := gainTime C }

theorem pair_read {d : ℕ} (C : Data d) (j : ℕ) (k : Key j) :
    after C (n C) (theta C) j k = p C j k := rfl

theorem next_pair_read {d : ℕ} (C : Data d) (hist : Hist) (j : ℕ) :
    (∫s, after C (n C) (theta C) (j+1) (nextKey j (pastLengths j hist) s) ∂lengthScalarLaw) =
      pNext C j (pastLengths j hist) := rfl

/-- Finite actual pre-noise KL controls the actual next KL. This is not
an added finite-outgoing hypothesis on the V01.06 projection receiver. -/
private theorem heat_amount {d : ℕ} [Nontrivial (Space d)] (C : Data d) [IsProbabilityMeasure (prior C)]
    (hist : Hist) (j : ℕ) (hf : pre C j (pastLengths j hist) ≠ ⊤) :
    (∫s, (preNoiseEntropy C.frame (n C) (theta C) (prior C) j (pastLengths j hist,s)).toReal ∂lengthScalarLaw) -
      (∫s, (h C (j+1) (nextKey j (pastLengths j hist) s)).toReal ∂lengthScalarLaw) =
      G C j (pastLengths j hist) := by
  let k := pastLengths j hist
  let A := fun s : ℝ => preNoiseEntropy C.frame (n C) (theta C) (prior C) j (k,s)
  let Y := fun s : ℝ => h C (j+1) (nextKey j k s)
  have mA : Measurable A := (preNoiseEntropy_measurable C.frame (n C) (theta C) (prior C) j).comp
    (measurable_const.prodMk (measurable_id : Measurable (id : ℝ→ℝ)))
  have finA : (∫⁻s, A s ∂lengthScalarLaw) ≠ ⊤ := hf
  have hθ : 0 ≤ theta C := by unfold theta Precision.ξ; positivity
  have support : ∀ᵐ s ∂lengthScalarLaw, s∈Ico (1/32:ℝ) (1/16) :=
    (V0106SharedMeasuredEndpoint.length_interior d j).mono (fun _ hs=>⟨hs.1.le,hs.2⟩)
  have hy : ∀ᵐ s ∂lengthScalarLaw, Y s ≤ A s := by
    filter_upwards [support,ae_lt_top mA finA] with s hs ha
    have ht := V0106SourceHeat.retained C (n C) hθ hist j hs ha
    change Y s<⊤ ∧ 0≤r C (j+1) (nextKey j k s) ∧
      r C (j+1) (nextKey j k s)≤(A s).toReal-(Y s).toReal at ht
    exact (ENNReal.toReal_le_toReal ht.1.ne ha.ne).mp (sub_nonneg.mp (ht.2.1.trans ht.2.2))
  have finY : post C j k ≠ ⊤ := ne_top_of_le_ne_top finA (lintegral_mono_ae hy)
  let : IsProbabilityMeasure (VisitImpulseNativeRootAvLog.ref C) := V0106NativeSourceEntropy.prior_probability C
  let : IsProbabilityMeasure (gibbs (V C)) := by
    rw [←V0106NativeSourceEntropy.physical_heat_target C]
    exact HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  exact congrArg₂ (· - ·) (pre_read C j k hf) (post_read C j k finY)

/-- The j=0 endpoint uses the true seed density, not the positive-history
selection. Any V09.03 smooth representative of this same density law
has the identical terminal full pairing. -/
private theorem seed_match {d : ℕ} (C : Data d) (hist : Hist) (e : E C)
    (he : ⇑(native e)=chartMap C.frame 0 0)
    (k : Joint (Space d)→ℝ) (ck : ContDiff ℝ 2 k) (pk : ∀z,0<k z)
    (hD : ∀s∈Ioo lo hi, (fill (phase C hist 0) (spareCompletion (directions C s))).map (native e) =
      densityLaw (vol d (VisitStackAuxiliaryFullLabels.M C.p (n C))) (obs (native e) (raw k (spareCompletion (directions C s))))) :
    ∀ᵐ s ∂lengthScalarLaw, fullPair C hist 0 s =
      full C.L ((fill (phase C hist 0) (spareCompletion (directions C s))).map (native e))
        (obs (native e) (raw k (spareCompletion (directions C s)))) (shiftedTarget C) (directions C s) := by
  have eC : native e=V0106SharedMeasuredEndpoint.chart C :=
    Equiv.ext (fun x=>congrFun (he.trans (V0106SharedMeasuredEndpoint.chart_is_physical C).symm) x)
  obtain ⟨de,di⟩ := V0106SharedMeasuredEndpoint.packed_smooth C e eC.symm
  have sc : ContDiff ℝ 3 (native e) ∧ ContDiff ℝ 3 (native e).symm :=
    eC.symm ▸ V0106SharedMeasuredEndpoint.chart_smooth C
  filter_upwards [V0106SharedMeasuredEndpoint.length_interior d 0] with s hs
  have hs' : s∈Icc (0:ℝ) (1/16) := ⟨(by norm_num [lo] : (0:ℝ)≤lo).trans hs.1.le,hs.2.le⟩
  let a : Joint (Space d)→ℝ := fun _=>1
  let b := spareCompletion (directions C s)
  let f := obs (native e) (raw a b)
  have seed : (fill (phase C hist 0) b).map (native e)=densityLaw (vol d (VisitStackAuxiliaryFullLabels.M C.p (n C))) f :=
    (V0903OriginalSeedChart.actual C.p1 e de di (unit C.p (n C)) hs').1
  have eq : densityLaw (vol d (VisitStackAuxiliaryFullLabels.M C.p (n C))) (obs (native e) (raw k b)) =
      densityLaw (vol d (VisitStackAuxiliaryFullLabels.M C.p (n C))) f := (hD s hs).symm.trans seed
  let : (vol d (VisitStackAuxiliaryFullLabels.M C.p (n C))).IsAddHaarMeasure := by unfold vol; infer_instance
  have ar := VisitAmbientGainPDE.raw_jets a (contDiff_const : ContDiff ℝ 2 a) (fun _=>zero_lt_one) b
  obtain ⟨_,cf,pf⟩ := VisitFullArrayChart.positive_C2_density_of_chart
    (vol d (VisitStackAuxiliaryFullLabels.M C.p (n C))) (native e) sc.1 sc.2 _ ar.1 ar.2
  have same := V0903QuantitativeTerminalMeans.coincide (native e) sc.1 sc.2 k ck pk b f cf.continuous pf eq
  unfold fullPair V0106SharedMeasuredEndpoint.lifted V0106SharedMeasuredEndpoint.observed
  rw [←eC]
  change full C.L ((fill (phase C hist 0) b).map (native e)) f (shiftedTarget C) (directions C s)=
    full C.L ((fill (phase C hist 0) b).map (native e)) (obs (native e) (raw k b)) (shiftedTarget C) (directions C s)
  exact congrArg (fun g => full C.L ((fill (phase C hist 0) b).map (native e)) g (shiftedTarget C) (directions C s)) same.symm

private theorem mean_match {d : ℕ} (C : Data d) (hist : Hist) (j : ℕ) (e : E C)
    (he : ⇑(native e)=chartMap C.frame 0 0)
    (k : Joint (Space d)→ℝ) (ck : ContDiff ℝ 2 k) (pk : ∀z,0<k z)
    (hD : ∀s∈Ioo lo hi, (fill (phase C hist j) (spareCompletion (directions C s))).map (native e) =
      densityLaw (vol d (VisitStackAuxiliaryFullLabels.M C.p (n C))) (obs (native e) (raw k (spareCompletion (directions C s))))) :
    (∫s, fullPair C hist j s ∂lengthScalarLaw) =
      ∫s, full C.L ((fill (phase C hist j) (spareCompletion (directions C s))).map (native e))
        (obs (native e) (raw k (spareCompletion (directions C s)))) (shiftedTarget C) (directions C s) ∂lengthScalarLaw := by
  apply integral_congr_ae
  cases j with
  | zero => exact seed_match C hist e he k ck pk hD
  | succ step => exact V0106SharedMeasuredEndpoint.positive_match C hist step e he k ck pk hD

set_option maxHeartbeats 900000 in
/-- On every actual normalized history, the verified all-history V09.03
projection yields the existing V01.06 projection row on those same reads. -/
theorem actual (W : ReadsOf) (gainTime : ∀ {d : ℕ}, Data d→ℝ) :
    ∃ B₀ : ℕ, TerminalProjection (reads W) (prices B₀ gainTime) := by
  obtain ⟨N,B₀,proj⟩ := V0903OriginalProjectionAll.actual
  refine ⟨B₀,N,?_⟩
  intro d _ C hA hAdm _ hist j _ stock
  obtain ⟨_,hd,_,_,h0,hmin⟩ := hAdm
  have hd' : 0<d := hd
  obtain ⟨e,he,each⟩ := proj C hA hd' h0 hmin
  obtain ⟨k,ck,pk,hD,_,_,cost⟩ := each hist j
  have hF := mean_match C hist j e he k ck pk hD
  have hG := heat_amount C hist j stock.preFinite
  change delta C hist j-M C hist j/8-
    V0903OriginalProjectionAll.polynomialL B₀ C.L*(r C j (pastLengths j hist)+G C j (pastLengths j hist)+(eps C)^2)-
    V0903OriginalProjectionAll.polynomialQ B₀ C.q*Real.sqrt C.a*T C hist j ≤
    pNext C j (pastLengths j hist)-p C j (pastLengths j hist)
  unfold delta
  rw [hF,←hG]
  dsimp only [p,pNext,r,M,maxExtended,T,i,z,h,phase,directions,shiftedTarget,prior,n,theta,V,eps,nextKey]
  simpa only [after] using cost

end
end ColdStartV13.V0106OriginalTerminalProjection
#assert_standard_axioms ColdStartV13.V0106OriginalTerminalProjection.pair_read
#assert_standard_axioms ColdStartV13.V0106OriginalTerminalProjection.next_pair_read
#assert_standard_axioms ColdStartV13.V0106OriginalTerminalProjection.actual
#print axioms ColdStartV13.V0106OriginalTerminalProjection.actual
