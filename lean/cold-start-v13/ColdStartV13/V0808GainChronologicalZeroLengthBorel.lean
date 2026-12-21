import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808BorelSpatialJets
import ColdStartV13.VisitStackAuxiliaryFixedLengthRawDraw
import ColdStartV13.VisitStackOriginalWeightedScore
import ColdStartV13.VisitActualNativeMomentumEnergy
import ColdStartV13.VisitNativeTranslatedReference

/-! Exact zero-length native position-error pairing is Borel in the
precision bracket. The compact raw law is a pushforward of the actual
old phase and its original Gaussian coordinates; the likelihood and
the originally selected E are never reselected by a Borel choice. -/
namespace ColdStartV13.V0808GainChronologicalZeroLengthBorel
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs observed_full)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained mass)
open ColdStartV13.VisitSparePhysical (basis precisionGain)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthRawDraw (fill measurable_fill)
open ColdStartV13.VisitObservedPhaseWhite (observeMomentum momentumObservedLaw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets mid)
open ColdStartV13.VisitActualNativeMomentumEnergy (rawRead rawRead_meas observedMark)
open ColdStartV13.VisitActualPhaseMomentumL2 (score)
open ColdStartV13.VisitStackFullSourceLaw (rawLog)
open ColdStartV13.VisitStackOriginalWeightedScore (dx)
open ColdStartV13.VisitStackConditionalReference (heat heat_pos)
open ColdStartV13.VisitStackScheduledReference (heat_eq)
open ColdStartV13.VisitNativeTranslatedReference (ref reference_density)
open ColdStartV13.VisitChartContinuity (obs det_inverse)
open ColdStartV13.VisitFullArrayChart (positive_C2_density_of_chart determinant_C2)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos stdDensity_contDiff pairDensity pairDensity_contDiff)
open scoped BigOperators RealInnerProductSpace ContDiff
noncomputable section

variable {d p h m : ℕ}
local notation "X" => Space d
local notation "A" m:max => ArraySpace m d
local notation "S" m:max => State d m
local notation "sp" => Fin.last (physicalCount p h+size p h)

/-- Unlike the coordinatewise zero support lemma, this also pins the
nonzero spare coefficient to exactly 1. -/
theorem column_basis (ζ : Reduction p (h+1)) {q : ℝ} (hq : 10≤q) :
    column ζ 0 q=basis sp := by
  let β := precisionGain q
  let η := physicalCoeffs ζ 0
  have hβ : 0<β := (precisionGain_bounds hq).1
  have hη : η=0 := by
    funext j
    change retained p (h+1) ζ 0 _=0
    simp only [retained,zero_mul]
  have hm : mass η=0 := by
    rw [hη]
    simp [mass]
  have hη₁ : mass η<1 := by rw [hm]; norm_num
  have hf : (fun j=>β*column ζ 0 q j)=full β η :=
    observed_full η hη₁ hβ
  funext j
  apply mul_left_cancel₀ hβ.ne'
  rw [congrFun hf j]
  induction j using Fin.lastCases with
  | cast j =>
    simp only [full,Fin.lastCases_castSucc,hη,Pi.zero_apply,basis,Fin.castSucc_ne_last,
      ite_false,mul_zero]
  | last =>
    simp only [full,Fin.lastCases_last,hm,sub_zero,Real.sqrt_sq hβ.le,basis,ite_true,mul_one]

private theorem raw_measurable (k : ℝ→Joint X→ℝ) (hk : Measurable k.uncurry) (b : Fin m→ℝ) :
    Measurable (fun z : ℝ×S m=>raw (k (max 10 z.1)) b z.2) := by
  let W : S m→Joint X := fun y=>WithLp.toLp 2 (rawRead b y)
  have hW : Measurable W := (WithLp.measurable_toLp 2 _).comp (rawRead_meas b)
  have hC : Measurable (fun z : ℝ×S m=>max 10 z.1) := measurable_const.max measurable_fst
  have h := hk.comp (hC.prodMk (hW.comp measurable_snd))
  exact ((pairDensity_contDiff stdDensity stdDensity_contDiff).continuous.measurable.comp measurable_snd).mul h

private theorem score_measurable (k : ℝ→Joint X→ℝ) (hk : Measurable k.uncurry)
    (hK : ∀ p,10≤p→ContDiff ℝ 2 (k p) ∧ ∀ y,0<k p y) :
    Measurable (fun z : ℝ×(X×X)=>score (k (max 10 z.1)) (max 10 z.1) z.2) := by
  let V := fun q : ℝ×X=>fun y : X=>mid (k (max 10 q.1)) (q.2,y)
  let P : ℝ×(X×X)→(ℝ×X)×X := fun y=>((y.1,y.2.1),y.2.2)
  have hP : Measurable P := (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have hV : Measurable V.uncurry := (hk.comp
    (((measurable_const.max measurable_fst).comp measurable_fst).prodMk
      ((WithLp.measurable_toLp 2 _).comp (measurable_fst.snd.prodMk measurable_snd)))).log
  have hD (q : ℝ×X) : Differentiable ℝ (V q) := by
    have h := hK (max 10 q.1) (le_max_left _ _)
    have hm : ContDiff ℝ 2 (mid (k (max 10 q.1))) :=
      ((h.1.log (fun y=>(h.2 y).ne')).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff)
    exact (hm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  have hp : Measurable precisionGain := by unfold precisionGain; fun_prop
  exact (hp.comp (measurable_const.max measurable_fst)).inv.smul
    ((V0808BorelSpatialJets.fderiv_joint V hV hD).comp hP)

set_option maxHeartbeats 1400000 in
/-- The measurable analytical error, in the exact physical position
convention. This is independent of any choice of Book witness in p. -/
theorem pointwise_borel (μ : Measure X) [IsProbabilityMeasure μ]
    (E : S m≃S m) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (D : A m→L[ℝ]X) {ρ : ℝ} (hρ : 0<ρ)
    (b : Fin m→ℝ) (k : ℝ→Joint X→ℝ) (hk : Measurable k.uncurry)
    (hK : ∀ p,10≤p→ContDiff ℝ 2 (k p) ∧ ∀ y,0<k p y) :
    let V := fun p (y : S m)=>dx (fderiv ℝ
      (fun y=>Real.log (obs E (raw (k (max 10 p)) b) y/ref μ (ρ^2) D y)) y)-
      dx (fderiv ℝ (rawLog μ (raw (k (max 10 p)) b)) (E.symm y))
    Measurable (fun z : ℝ×S m=>⟪V z.1 z.2,observedMark (k (max 10 z.1)) (max 10 z.1) b E z.2⟫_ℝ) ∧
    Measurable (fun z : ℝ×S m=>⟪dx (fderiv ℝ (rawLog μ (raw (k (max 10 z.1)) b)) (E.symm z.2)),
      observedMark (k (max 10 z.1)) (max 10 z.1) b E z.2⟫_ℝ) := by
  intro V
  let f := fun p=>raw (k (max 10 p)) b
  let P := fun p (y : S m)=>Real.log (obs E (f p) y/ref μ (ρ^2) D y)
  let U := fun p=>rawLog μ (f p)
  let Z : ℝ×S m→ℝ×S m := fun w=>(w.1,E.symm w.2)
  have hZ : Measurable Z := measurable_fst.prodMk (hI.continuous.measurable.comp measurable_snd)
  have hF : Measurable f.uncurry := raw_measurable k hk b
  have hDet : Continuous (fun U : S m→L[ℝ]S m=>U.det) := determinant_C2.continuous
  have hD : Measurable (fun w : S m=>|(fderiv ℝ E.symm w).det|) :=
    continuous_abs.measurable.comp
      (hDet.measurable.comp (hI.continuous_fderiv (by norm_num)).measurable)
  have hR := (reference_density μ (sq_pos_of_pos hρ) D).2
  have hPm : Measurable P.uncurry := by
    change Measurable (fun w : ℝ×S m=>Real.log
      (|(fderiv ℝ E.symm w.2).det| * f w.1 (E.symm w.2) / ref μ (ρ^2) D w.2))
    exact (((hD.comp measurable_snd).mul (hF.comp hZ)).div
      (hR.1.continuous.measurable.comp measurable_snd)).log
  have hPD (p : ℝ) : Differentiable ℝ (P p) := by
    let V₀ := vol d m
    let : V₀.IsAddHaarMeasure := by unfold V₀ vol; infer_instance
    have h := hK (max 10 p) (le_max_left _ _)
    obtain ⟨hf,hfP⟩ := raw_jets (k (max 10 p)) h.1 h.2 b
    obtain ⟨_,hObs,hObsP⟩ := positive_C2_density_of_chart V₀ E hE hI (f p) hf hfP
    exact ((hObs.div hR.1 (fun y=>(hR.2 y).ne')).log
      (fun y=>(div_pos (hObsP y) (hR.2 y)).ne')).differentiable (by norm_num)
  have hUnit : ContDiff ℝ 2 (fun y : S m=>heat μ 1 y.1*stdDensity y.2) := by
    have hH : ContDiff ℝ 2 (fun x : X=>heat μ 1 x) := by
      simp_rw [heat_eq,one_pow]
      exact (ColdStartV13.HeatEquation.gaussian_density_contDiff_pos μ (zero_lt_one : (0:ℝ)<1)).1
    exact (hH.comp contDiff_fst).mul (stdDensity_contDiff.comp contDiff_snd)
  have hUm : Measurable U.uncurry :=
    hF.log.sub (hUnit.continuous.measurable.log.comp measurable_snd)
  have hUD (p : ℝ) : Differentiable ℝ (U p) := by
    have h := hK (max 10 p) (le_max_left _ _)
    obtain ⟨hf,hfP⟩ := raw_jets (k (max 10 p)) h.1 h.2 b
    exact ((hf.log (fun y=>(hfP y).ne')).sub
      (hUnit.log (fun y=>(mul_pos (heat_pos μ (by norm_num) y.1) (stdDensity_pos y.2)).ne'))).differentiable
        (by norm_num)
  let J := (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((compL ℝ X (S m) ℝ).flip (inl ℝ X (A m)))
  have hVm : Measurable V.uncurry :=
    (J.continuous.measurable.comp (V0808BorelSpatialJets.fderiv_joint P hPm hPD)).sub
      (J.continuous.measurable.comp ((V0808BorelSpatialJets.fderiv_joint U hUm hUD).comp hZ))
  have hT : Measurable (fun w : ℝ×S m=>(w.1,rawRead b (E.symm w.2))) :=
    measurable_fst.prodMk ((rawRead_meas b).comp (hI.continuous.measurable.comp measurable_snd))
  have hZ₀ : Measurable
      (fun w : ℝ×S m=>observedMark (k (max 10 w.1)) (max 10 w.1) b E w.2) :=
    (toDual ℝ X).symm.continuous.measurable.comp ((score_measurable k hk hK).comp hT)
  have hInner : Measurable (fun z : X×X=>⟪z.1,z.2⟫_ℝ) := continuous_inner.measurable
  exact ⟨hInner.comp (hVm.prodMk hZ₀),hInner.comp
    ((J.continuous.measurable.comp ((V0808BorelSpatialJets.fderiv_joint U hUm hUD).comp hZ)).prodMk hZ₀)⟩

/-- Integrating the same actual signed analytical function is a Borel
operation. Momentum attenuation contributes an independent original
standard Gaussian in the existing old-phase observation formula. -/
theorem mean_borel (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hp : 1≤p)
    (ζ : Reduction p (h+1)) (E : S (M p h)≃S (M p h)) (hE : Measurable E)
    (F : ℝ×S (M p h)→ℝ) (hF : Measurable F) :
    Measurable (fun q=>∫ y,F (q,y) ∂observed Λ ζ 0 (max 10 q) rfl E) := by
  let B := fun q=>precisionGain (max 10 q)
  let σ := fun q=>Real.sqrt (1-(B q)^2)
  let G := ((Λ.prod (stdGaussian X)).prod (stdGaussian (A (M p h))))
  let D := fun q (y : ((X×X)×X)×A (M p h))=>E (fill (lift (basis sp))
    (observeMomentum (B q) (σ q) y.1,y.2))
  have hmB : Measurable B := by unfold B precisionGain; fun_prop
  have hmσ : Measurable σ := by unfold σ; fun_prop
  have hObs : Measurable (fun z : ℝ×(((X×X)×X)×A (M p h))=>
      observeMomentum (B z.1) (σ z.1) z.2.1) := by
    unfold observeMomentum
    fun_prop
  have hD : Measurable D.uncurry := hE.comp ((measurable_fill _).comp
    (hObs.prodMk measurable_snd.snd))
  have hMap (q : ℝ) : observed Λ ζ 0 (max 10 q) rfl E=G.map (D q) := by
    have hRaw : observed Λ ζ 0 (max 10 q) rfl (id : S (M p h)→S (M p h))=
        ((momentumObservedLaw Λ (B q) (σ q)).prod (stdGaussian (A (M p h)))).map
          (fill (lift (basis sp))) := by
      have h := VisitStackAuxiliaryFixedLengthRawDraw.actual Λ hp ζ rfl
        (by norm_num : (0:ℝ)∈Icc 0 (1/16)) (le_max_left 10 q)
      dsimp only at h
      rw [column_basis ζ (le_max_left 10 q)] at h
      exact h
    have hPush : observed Λ ζ 0 (max 10 q) rfl E=
        (observed Λ ζ 0 (max 10 q) rfl (id : S (M p h)→S (M p h))).map E := by
      change (wide Λ ζ 0 (max 10 q)).map (⇑E ∘ take rfl)=((wide Λ ζ 0 (max 10 q)).map (take rfl)).map E
      rw [Measure.map_map hE (measurable_take rfl)]
    have hm : Measurable (observeMomentum (B q) (σ q) : (X×X)×X→X×X) := by
      unfold observeMomentum
      fun_prop
    have hProd : G.map (Prod.map (observeMomentum (B q) (σ q)) (id : A (M p h)→A (M p h)))=
        (momentumObservedLaw Λ (B q) (σ q)).prod (stdGaussian (A (M p h))) := by
      simpa only [G,Measure.map_id,momentumObservedLaw] using
        (Measure.map_prod_map (Λ.prod (stdGaussian X)) (stdGaussian (A (M p h))) hm
          (measurable_id : Measurable (id : A (M p h)→A (M p h)))).symm
    (rw [hPush,hRaw,←hProd,Measure.map_map (measurable_fill _) (hm.prodMap measurable_id),
      Measure.map_map hE ((measurable_fill _).comp (hm.prodMap measurable_id))]; rfl)
  let J := fun z : ℝ×(((X×X)×X)×A (M p h))=>F (z.1,D z.1 z.2)
  have hJ : Measurable J := hF.comp (measurable_fst.prodMk hD)
  have hM : Measurable (fun q=>∫ y,J (q,y) ∂G) :=
    hJ.stronglyMeasurable.integral_prod_right.measurable
  suffices he : (fun q=>∫ y,F (q,y) ∂observed Λ ζ 0 (max 10 q) rfl E)=
      (fun q=>∫ y,J (q,y) ∂G) by rwa [he]
  funext q
  rw [hMap q]
  have hDq : Measurable (D q) := hD.comp (measurable_const.prodMk measurable_id)
  have hFq : Measurable (fun y : S (M p h)=>F (q,y)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  exact integral_map hDq.aemeasurable hFq.aestronglyMeasurable

end
end ColdStartV13.V0808GainChronologicalZeroLengthBorel
#assert_standard_axioms ColdStartV13.V0808GainChronologicalZeroLengthBorel.column_basis
#assert_standard_axioms ColdStartV13.V0808GainChronologicalZeroLengthBorel.pointwise_borel
#assert_standard_axioms ColdStartV13.V0808GainChronologicalZeroLengthBorel.mean_borel
#print axioms ColdStartV13.V0808GainChronologicalZeroLengthBorel.mean_borel
