import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalZeroReductionEnergy
import ColdStartV13.V0808GainChronologicalZeroLengthBorel
import ColdStartV13.V0808MixedT4NativeDensityBorelCore
import ColdStartV13.VisitMeanForceJointVelocity

/-! The literal positive-length anchor error is a joint Borel function of
length and precision. All raw coordinates come from a fixed product of
the original old phase with its two original Gaussian sources. -/
namespace ColdStartV13.V0808GainChronologicalZeroReductionBorel

open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction bare)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitStackAuxiliaryFixedLengthRawDraw (fill measurable_fill)
open ColdStartV13.VisitCoefficientPhysicalPath (retained)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitSparePhysical (precisionGain observedColumn scaledSpare spareGain)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (observeMomentum momentumObservedLaw)
open ColdStartV13.VisitActualNativeMomentumEnergy (rawRead observedMark)
open ColdStartV13.VisitNativeTranslatedReference (ref reference_density)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitFullArrayChart (positive_C2_density_of_chart)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitStackOriginalWeightedScore (dx)
open ColdStartV13.VisitTerminalCharts (clip clip_mem clip_eq clip_meas)
open ColdStartV13.V0808MixedT4NativeDensityBorelCore (read_meas obs_raw_meas)
open ColdStartV13.VisitMeanForceNativeSmoothPath (native_lift_sum)
open ColdStartV13.V0808GainChronologicalZeroReductionEnergy (difference)
open ColdStartV13.GibbsCurvature
open private score_measurable from ColdStartV13.V0808GainChronologicalZeroLengthBorel
open scoped RealInnerProductSpace ContDiff BigOperators
noncomputable section

variable {d p h : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M p h) d
local notation "S" => State d (M p h)
local notation "P" => ℝ×ℝ

private def len (v : P) := clip (1/16) v.1
private def prec (v : P) := max 10 v.2

private theorem prec_meas : Measurable prec := measurable_const.max measurable_snd
private theorem len_mem (v : P) : len v∈Icc (0:ℝ) (1/16) := clip_mem (by norm_num) _
private theorem beta_meas : Measurable (precisionGain ∘ prec) := by
  have h : Measurable precisionGain := by unfold precisionGain; fun_prop
  exact h.comp prec_meas

private theorem column_meas (ζ : Reduction p (h+1)) (i : Fin (M p h)) :
    Measurable (fun v : P=>column ζ (len v) (prec v) i) := by
  let b := fun v : P=>physicalCoeffs ζ (len v)
  let e := fun v : P=>spareCompletion (b v)
  let β := precisionGain ∘ prec
  let j := Fin.last (physicalCount p h+size p h)
  have hB (k : Fin (physicalCount p h+size p h)) : Measurable (fun v : P=>b v k) := by
    simp only [b,physicalCoeffs,Function.comp_apply,retained]
    exact ((clip_meas (1/16)).comp measurable_fst).mul_const _
  have hE (k : Fin (M p h)) : Measurable (fun v : P=>e v k) := by
    induction k using Fin.lastCases with
    | cast k => simpa only [e,spareCompletion,Fin.snoc_castSucc] using hB k
    | last =>
      simp only [e,spareCompletion,Fin.snoc_last]
      exact (measurable_const.sub (Finset.measurable_sum _ (fun k _=>(hB k).pow_const 2))).sqrt
  have hβ : Measurable β := beta_meas
  have hγ : Measurable (fun v : P=>spareGain (e v) j (β v)) := by
    unfold spareGain
    exact (((hβ.pow_const 2).sub (measurable_const.sub ((hE j).pow_const 2))).sqrt).div (hE j)
  change Measurable (fun v : P=>observedColumn (e v) j (β v) i)
  by_cases hij : i=j
  · simp only [observedColumn,scaledSpare,ite_eq_left hij]
    exact (hγ.mul (hE i)).div hβ
  · simp only [observedColumn,scaledSpare,ite_eq_right hij]
    exact (hE i).div hβ

/-- Analytic position score on any one fixed physical chart. -/
private theorem position_meas (μ : Measure X) [IsProbabilityMeasure μ]
    (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (c : Fin (M p h)→ℝ) (v : ℝ) (hv : 0<v)
    (k : ℝ→Joint X→ℝ) (mk : Measurable k.uncurry)
    (hk : ∀ q,10≤q→ContDiff ℝ 2 (k q) ∧ ∀ y,0<k q y)
    (ζ : Reduction p (h+1)) :
    let b := fun z : P=>column ζ (len z) (prec z)
    let L := fun z : P=>fun y : S=>Real.log (obs E (raw (k (prec z)) (b z)) y/
      ref μ v (lift c).adjoint y)
    Measurable (fun z : P×S=>dx (fderiv ℝ (L z.1) z.2)) := by
  intro b L
  have hRef := (reference_density μ hv (lift c).adjoint).2
  have hNum : Measurable (fun z : P×S=>obs E (raw (k (prec z.1)) (b z.1)) z.2) :=
    obs_raw_meas E hI k mk (b ∘ Prod.fst) (fun i=>(column_meas ζ i).comp measurable_fst)
      (prec ∘ Prod.fst) (prec_meas.comp measurable_fst) Prod.snd measurable_snd
  have mL : Measurable L.uncurry :=
    (hNum.div (hRef.1.continuous.measurable.comp measurable_snd)).log
  have dL (z : P) : Differentiable ℝ (L z) := by
    let V := vol d (M p h)
    let : V.IsAddHaarMeasure := by unfold V vol; infer_instance
    obtain ⟨hkC,hkP⟩ := hk (prec z) (le_max_left _ _)
    obtain ⟨hRaw,hPos⟩ := raw_jets (k (prec z)) hkC hkP (b z)
    obtain ⟨_,hObs,hObsP⟩ := positive_C2_density_of_chart V E hE hI _ hRaw hPos
    exact ((hObs.div hRef.1 (fun y=>(hRef.2 y).ne')).log
      (fun y=>(div_pos (hObsP y) (hRef.2 y)).ne')).differentiable (by norm_num)
  let J := (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((compL ℝ X S ℝ).flip (inl ℝ X A))
  exact J.continuous.measurable.comp (V0808BorelSpatialJets.fderiv_joint L mL dL)

private theorem mark_meas (E : S≃S) (hI : Continuous E.symm)
    (k : ℝ→Joint X→ℝ) (mk : Measurable k.uncurry)
    (hk : ∀ q,10≤q→ContDiff ℝ 2 (k q) ∧ ∀ y,0<k q y)
    (ζ : Reduction p (h+1)) :
    Measurable (fun z : P×S=>observedMark (k (prec z.1)) (prec z.1)
      (column ζ (len z.1) (prec z.1)) E z.2) := by
  let c := fun v : P=>column ζ (len v) (prec v)
  let Y := fun z : P×S=>E.symm z.2
  have mY : Measurable Y := hI.measurable.comp measurable_snd
  have mR : Measurable (fun z : P×S=>rawRead (c z.1) (Y z)) :=
    (WithLp.measurable_ofLp 2 (X×X)).comp
      (read_meas (c ∘ Prod.fst) (fun i=>(column_meas ζ i).comp measurable_fst) Y mY)
  let Q := fun z : P×S=>(z.1.2,rawRead (c z.1) (Y z))
  have mQ : Measurable Q := measurable_fst.snd.prodMk mR
  exact (toDual ℝ X).symm.continuous.measurable.comp ((score_measurable k mk hk).comp mQ)

private theorem mean_of_map {T U V : Type*} [MeasurableSpace T] [MeasurableSpace U]
    [MeasurableSpace V] (μ : Measure U) [SFinite μ]
    (D : T→U→V) (mD : Measurable D.uncurry) (F : T×V→ℝ) (mF : Measurable F) :
    Measurable (fun z : T=>∫y,F (z,y) ∂μ.map (D z)) := by
  have mJ : Measurable (fun z : T×U=>F (z.1,D z.1 z.2)) :=
    mF.comp (measurable_fst.prodMk mD)
  have hIntegral (z : T) : (∫y,F (z,y) ∂μ.map (D z))=∫x,F (z,D z x) ∂μ := by
    have mSection : Measurable (fun x : U=>(z,x)) := measurable_const.prodMk measurable_id
    have mFSection : Measurable (fun x : V=>(z,x)) := measurable_const.prodMk measurable_id
    have hDq : Measurable (D z) := mD.comp mSection
    have hFq : Measurable (fun y : V=>F (z,y)) := mF.comp mFSection
    exact integral_map_of_stronglyMeasurable (μ:=μ) hDq hFq.stronglyMeasurable
  have hEq : (fun z : T=>∫y,F (z,y) ∂μ.map (D z))=fun z=>∫x,F (z,D z x) ∂μ :=
    funext hIntegral
  rw [hEq]
  exact (mJ.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable

/-- Integrate a joint Borel function on the exact moving observation law
after length/precision clipping, using the common original phase draw. -/
private theorem mean_meas (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hp : 1≤p)
    (ζ : Reduction p (h+1)) (E : S≃S) (hE : Measurable E)
    (F : P×S→ℝ) (mF : Measurable F) :
    Measurable (fun z : P=>∫ y,F (z,y) ∂observed Λ ζ (len z) (prec z) rfl E) := by
  let U := ((X×X)×X)×A
  let G : Measure U := (Λ.prod (stdGaussian X)).prod (stdGaussian A)
  let β := precisionGain ∘ prec
  let σ := fun z : P=>√(1-(β z)^2)
  let b := fun z : P=>column ζ (len z) (prec z)
  let W := fun z : P×U=>observeMomentum (β z.1) (σ z.1) z.2.1
  let D := fun z : P=>fun x : U=>E (fill (lift (b z)) (W (z,x),x.2))
  have mβ : Measurable β := beta_meas
  have mσ : Measurable σ := (measurable_const.sub (mβ.pow_const 2)).sqrt
  have mW : Measurable W := by
    unfold W observeMomentum
    exact measurable_snd.fst.fst.fst.prodMk
      (((mβ.comp measurable_fst).smul measurable_snd.fst.fst.snd).add
        ((mσ.comp measurable_fst).smul measurable_snd.fst.snd))
  let C := fun z : P×U=>(lift (b z.1)).adjoint z.2.2
  have mC : Measurable C :=
    ((WithLp.measurable_ofLp 2 (X×X)).comp
      (read_meas (b ∘ Prod.fst) (fun i=>(column_meas ζ i).comp measurable_fst)
        (fun z : P×U=>((0:X),z.2.2)) (measurable_const.prodMk measurable_snd.snd))).snd
  let Q := fun z : P×U=>lift (b z.1) ((W z).2-C z)
  have mQ : Measurable Q := by
    have he (z : P×U) : Q z=∑ i,b z.1 i • lift (fun j=>if j=i then 1 else 0) ((W z).2-C z) :=
      native_lift_sum _ _
    rw [show Q=(fun z : P×U=>∑i,b z.1 i • lift (fun j=>if j=i then 1 else 0) ((W z).2-C z)) from
      funext he]
    exact Finset.measurable_sum _ (fun i _=>((column_meas ζ i).comp measurable_fst).smul
      ((lift (fun j=>if j=i then 1 else 0)).continuous.measurable.comp (mW.snd.sub mC)))
  have mD : Measurable D.uncurry :=
    hE.comp (mW.fst.prodMk (measurable_snd.snd.add mQ))
  have hMap (z : P) : observed Λ ζ (len z) (prec z) rfl E=G.map (D z) := by
    have hW : Measurable (observeMomentum (β z) (σ z) : (X×X)×X→X×X) := by
      unfold observeMomentum
      fun_prop
    have hP : G.map (Prod.map (observeMomentum (β z) (σ z)) (id : A→A))=
        (momentumObservedLaw Λ (β z) (σ z)).prod (stdGaussian A) := by
      have he := (Measure.map_prod_map (Λ.prod (stdGaussian X)) (stdGaussian A) hW
        (measurable_id : Measurable (id : A→A))).symm
      rw [Measure.map_id] at he
      exact he
    have hRaw : observed Λ ζ (len z) (prec z) rfl (id : S→S)=
        ((momentumObservedLaw Λ (β z) (σ z)).prod (stdGaussian A)).map (fill (lift (b z))) :=
      VisitStackAuxiliaryFixedLengthRawDraw.actual Λ hp ζ rfl (len_mem z) (le_max_left _ _)
    rw [V0808GainChronologicalPairTransfer.map_original Λ ζ (len z) (prec z) E hE,
      hRaw,←hP,Measure.map_map (measurable_fill _) (hW.prodMap measurable_id),
      Measure.map_map hE ((measurable_fill _).comp (hW.prodMap measurable_id))]
    rfl
  let : SFinite G := by unfold G; infer_instance
  have hLaw : (fun z : P=>∫y,F (z,y) ∂observed Λ ζ (len z) (prec z) rfl E) =
      (fun z : P=>∫y,F (z,y) ∂G.map (D z)) :=
    funext (fun z=>congrArg (fun μ : Measure S=>∫y,F (z,y) ∂μ) (hMap z))
  rw [hLaw]
  exact mean_of_map G D mD F mF

/-- This is the analytic difference/normalized-mark integrand already
priced in the energy theorem; the bracket can now integrate it jointly. -/
theorem actual (C : Data d)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p (h+1)) (E R : State d (M C.p h)≃State d (M C.p h))
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hR : ContDiff ℝ 3 R) (hRI : ContDiff ℝ 3 R.symm)
    (c c₀ : Fin (M C.p h)→ℝ) {ρ t : ℝ} (hρ : 0<ρ) (ht : t∈Icc (0:ℝ) (1/2))
    (k : ℝ→Joint X→ℝ) (mk : Measurable k.uncurry)
    (hk : ∀ q,10≤q→ContDiff ℝ 2 (k q) ∧ ∀ y,0<k q y) :
    Measurable (fun z : P=>
      let b := column ζ (clip (1/16) z.1) (max 10 z.2)
      ∫ y,⟪difference C E R c c₀ ρ t (k (max 10 z.2)) b y,
        observedMark (k (max 10 z.2)) (max 10 z.2) b E y⟫_ℝ
        ∂observed Λ ζ (clip (1/16) z.1) (max 10 z.2) rfl E) := by
  let μ := gibbs (scaledPotential C.U C.a)
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
      C.hsc C.hU.continuous C.x₀ C.hmode))
  have ht₀ : 0<1-t^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  let S₀ := State d (M C.p h)
  let g := fun z : P×S₀=>(z.1,R (E.symm z.2))
  have mg : Measurable g := measurable_fst.prodMk
    ((hR.continuous.measurable.comp hI.continuous.measurable).comp measurable_snd)
  have hA := position_meas μ E hE hI c (ρ^2) (sq_pos_of_pos hρ) k mk hk ζ
  have hB := position_meas μ R hR hRI c₀ (1-t^2) ht₀ k mk hk ζ
  have hD : Measurable (fun z : P×S₀=>
      difference C E R c c₀ ρ t (k (prec z.1)) (column ζ (len z.1) (prec z.1)) z.2) :=
    hA.sub (hB.comp mg)
  have mInner : Measurable (fun z : X×X=>⟪z.1,z.2⟫_ℝ) := continuous_inner.measurable
  exact mean_meas Λ C.p1 ζ E hE.continuous.measurable _
    (mInner.comp (hD.prodMk (mark_meas E hI.continuous k mk hk ζ)))

end
end ColdStartV13.V0808GainChronologicalZeroReductionBorel
#assert_standard_axioms ColdStartV13.V0808GainChronologicalZeroReductionBorel.actual
