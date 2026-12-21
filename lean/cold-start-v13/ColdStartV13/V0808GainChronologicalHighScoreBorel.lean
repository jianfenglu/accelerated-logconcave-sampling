import ColdStartV13.V0808GainChronologicalFieldBorel
import ColdStartV13.V0808GainChronologicalColumnBorel
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalObservedBorel
import ColdStartV13.V0808GainChronologicalHighScoreRead
import ColdStartV13.VisitStackScheduledReference

/-! The chronology's exact upper position, static curvature and B2
profiles are jointly Borel. Both derivatives are of genuine smooth
native fields, and the momentum input to B2 is held fixed. -/
namespace ColdStartV13.V0808GainChronologicalHighScoreBorel
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitCoefficientPhysicalPath (retained)
open VisitNativeTraceRead (atom peek)
open VisitNativeTranslatedReference (ref)
open VisitStackOriginalWeightedScore (dx)
open VisitStackFullSourceLaw (rawLog)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitActualAngularMixed (Z arrayJac)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitSparePhysical (precisionGain)
open VisitJointPhaseWhite (Joint)
open VisitTerminalCharts (clip clip_mem clip_meas)
open VisitGramGeometry (hsSq)
open VisitActualMatrixAdjoint (std)
open V0808GainNativeTangents (compactPath)
open V0808GainNativeWindowB2Charge (fixedArray physicalW)
open V0808GainNativeHighCostSplit (fixedMultiplier fixedMultiplier_smooth)
open V0808GainChronologicalSideFrames (radial testedVector)
open V0808GainChronologicalMixedMarks (direction)
open V0808GainStockScoreChronological (Admissible)
open V0808PaidGainHessian (prior root root_geometry)
open scoped ContDiff ENNReal BigOperators Gradient
noncomputable section
set_option maxHeartbeats 1400000
variable {d h : ℕ} {T : Type*} [MeasurableSpace T]
local notation "X" => Space d
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "N" C:max => physicalCount (Data.p C) h+size (Data.p C) h
open V0808GainChronologicalJointPayBorel (column_meas)

theorem actual (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (s p : T→ℝ) (ms : Measurable s) (mp : Measurable p)
    (u : T→Fin (Total C.p (h+1))→ℝ) (mu : ∀i,Measurable (fun t=>u t i))
    {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (D : A C→L[ℝ]X)
    (E : S C≃S C) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (k : ℝ→Joint X→ℝ) (mk : Measurable k.uncurry) (hk : Admissible Λ k) :
    let s' := fun q=>clip (1/16) (s q)
    let p' := fun q=>max 10 (p q)
    let ζ₀ := (H ▸ ζ : Reduction C.p (h+1))
    let b := fun q=>column (height:=h) ζ₀ (s' q) (p' q)
    let j := Fin.last (N C)
    let α := fun q=>precisionGain (p' q)*b q j
    let L := fun q y=>Real.log (obs E (raw (k (p' q)) (b q)) y/ref (prior C) (r^2) D y)
    let L₀ := fun q=>rawLog (prior C) (raw (k (p' q)) (b q))
    let Z := fun q=>observedMark (k (p' q)) (p' q) (b q) E
    let R := (radial (h:=h) C).toContinuousLinearMap
    let B := fun (y : S C)=>root C r hr (y.1+D y.2)
    let τ₀ := fun q : T×S C=>α q.1 • Z q.1 q.2
    let costD := fun q : T×S C=>‖dx (fderiv ℝ (L q.1) q.2-fderiv ℝ (L₀ q.1) (E.symm q.2))‖^2
    let costX := fun q : T×S C=>‖dx (fderiv ℝ (L q.1) q.2)‖^2
    let costR := fun q : T×S C=>‖B q.2 (τ₀ q)‖^2
    let costW := fun q : T×S C=>hsSq (std (I:=Fin d))
      (fderiv ℝ (fun x=>fixedMultiplier E R (fixedArray j q.2) (testedVector C (u q.1)) x (τ₀ q)) q.2.1)
    Measurable costD ∧ Measurable costX ∧ Measurable costR ∧ Measurable costW := by
  intro s' p' ζ₀ b j α L L₀ Z R B τ₀ costD costX costR costW
  let a := fun t=>retained C.p (h+1) ζ₀ (s' t)
  have mp' : Measurable p' := measurable_const.max mp
  have ms' : Measurable s' := (clip_meas _).comp ms
  have hp (q : T) : 10≤p' q := le_max_left _ _
  have hs (q : T) : s' q∈Icc (0:ℝ) (1/16) := clip_mem (by norm_num) _
  have ma (i : Fin (Total C.p (h+1))) : Measurable (fun q=>a q i) := ms'.mul_const _
  obtain ⟨mb,mw⟩ := column_meas (h:=h) p' mp' a u ma mu
  have hCol (q : T) : compactPath (h:=h) (p' q) (fun _=>a q) 0=b q :=
    (V0808GainNativeTangents.physical C.p1 ζ₀ (hs q) (hp q)).2.1
  simp_rw [hCol] at mb
  let β := fun q=>precisionGain (p' q)
  have mβ : Measurable β := by unfold β precisionGain; fun_prop
  obtain ⟨_,_,_,mz,mL⟩ := V0808GainChronologicalFieldBorel.measured (prior C) (sq_pos_of_pos hr) D E hE hI
    R (radial (h:=h) C).symm.toContinuousLinearMap j k mk
    (fun p hp=>⟨(hk p hp).1,(hk p hp).2.1⟩) p' mp' hp β mβ b
    (fun q=>direction ζ₀ (u q) (s' q) (p' q)) mb mw
  let : MeasurableSpace (S C→L[ℝ]ℝ) := borel _
  let : BorelSpace (S C→L[ℝ]ℝ) := ⟨rfl⟩
  have mL' : Measurable (fun q : T×S C=>fderiv ℝ (L q.1) q.2) := mL
  let pos := ((InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((compL ℝ X (S C) ℝ).flip (inl ℝ X (A C)))
  have mX : Measurable costX := ((pos.continuous.measurable.comp mL').norm).pow_const 2
  let z₀ := fun q : T×S C=>(β q.1)⁻¹ • VisitActualAngularMixed.Z (k (p' q.1)) (b q.1) E q.2
  have hz (q : T×S C) : Z q.1 q.2=z₀ q := by
    simp only [Z,z₀,β,observedMark,VisitActualPhaseMomentumL2.score,VisitActualNativeMomentumEnergy.rawRead,
      VisitActualAngularMixed.Z,Function.comp_apply,VisitGainNativeSpare.momentum,gradient,map_smul]
  have mα : Measurable α := mβ.mul (mb j)
  have mZ : Measurable τ₀ := by
    unfold τ₀
    simp_rw [hz]
    exact (mα.comp measurable_fst).smul mz
  have cB : Continuous B := (root_geometry C hr hr₁).1.comp (continuous_fst.add (D.continuous.comp continuous_snd))
  have mR : Measurable costR :=
    ((continuous_fst.clm_apply continuous_snd).measurable.comp
      ((cB.measurable.comp measurable_snd).prodMk mZ)).norm.pow_const 2
  let F := fun q : T×S C=>raw (k (p' q.1)) (b q.1) q.2
  have mF : Measurable F := by
    have h := V0808MixedT4NativeDensityBorelCore.obs_raw_meas (Equiv.refl (S C))
      (by exact contDiff_id) k mk (b ∘ Prod.fst) (fun i=>(mb i).comp measurable_fst)
      (p' ∘ Prod.fst) (mp'.comp measurable_fst) Prod.snd measurable_snd
    have hObs : (fun z : T × S C =>
        obs (Equiv.refl (S C)) (raw (k (p' z.1)) (b z.1)) z.2) = F := by
      funext z
      change |(fderiv ℝ (_root_.id : S C → S C) z.2).det| * F z = F z
      have hdet : (ContinuousLinearMap.id ℝ (S C)).det = 1 := LinearMap.det_id
      rw [fderiv_id,hdet,abs_one,one_mul]
    exact hObs ▸ h
  let Lref := fun y : S C=>Real.log (VisitStackConditionalReference.heat (prior C) 1 y.1*
    VisitComplementDensity.stdDensity y.2)
  have cLref : ContDiff ℝ 2 Lref := by
    have hh : ContDiff ℝ 2 (fun x : X=>VisitStackConditionalReference.heat (prior C) 1 x) := by
      simp_rw [VisitStackScheduledReference.heat_eq,one_pow]
      exact (ColdStartV13.HeatEquation.gaussian_density_contDiff_pos (prior C) (zero_lt_one : (0:ℝ)<1)).1
    exact ((hh.comp contDiff_fst).mul
      (VisitComplementDensity.stdDensity_contDiff.comp contDiff_snd)).log (fun y=>
        (mul_pos (VisitStackConditionalReference.heat_pos (prior C) (by norm_num) y.1)
          (VisitComplementDensity.stdDensity_pos y.2)).ne')
  have mL₀ : Measurable L₀.uncurry := mF.log.sub (cLref.continuous.measurable.comp measurable_snd)
  have cL₀ (q : T) : Differentiable ℝ (L₀ q) := by
    obtain ⟨cF,hF⟩ := VisitAmbientGainPDE.raw_jets _ (hk (p' q) (hp q)).1 (hk (p' q) (hp q)).2.1 (b q)
    exact ((cF.differentiable (by norm_num)).log (fun y=>(hF y).ne')).sub (cLref.differentiable (by norm_num))
  have mL₀' := (V0808BorelSpatialJets.fderiv_joint L₀ mL₀ cL₀).comp
    (measurable_fst.prodMk (hI.continuous.measurable.comp measurable_snd))
  have mD : Measurable costD := ((pos.continuous.measurable.comp (mL'.sub mL₀')).norm).pow_const 2
  let t := fun q=>testedVector C (u q)
  have mt (i : Fin (M C.p h)) : Measurable (fun q=>t q i) := by
    refine Fin.lastCases ?_ (fun x=>?_) i
    · simpa only [t,testedVector,Fin.snoc_last] using (measurable_const : Measurable (fun _ : T=>(0:ℝ)))
    · simpa only [t,testedVector,Fin.snoc_castSucc] using mu (VisitStackAuxiliaryTreeRestriction.body x)
  let cMap := ((compL ℝ (A C) (S C) (A C)) (snd ℝ X (A C))).comp
    ((compL ℝ (A C) (S C) (S C)).flip (inr ℝ X (A C)))
  have cJac : Continuous (arrayJac E) := cMap.continuous.comp (hE.continuous_fderiv (by norm_num))
  let F₀ := fun (q : T×S C) (x : X)=>fixedMultiplier E R (fixedArray j q.2) (t q.1) x (τ₀ q)
  have mLift : Measurable (fun q : T×S C=>lift (d:=d) (t q.1) (τ₀ q)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp
      (((VisitLiteralColumnVelocity.liftColumnCLM (M C.p h) d).continuous.measurable.comp
        ((Measurable.of_eval mt).comp measurable_fst)).prodMk mZ)
  have mA : Measurable (fun z : (T×S C)×X=>(z.2,fixedArray j z.1.2)) :=
    measurable_snd.prodMk (measurable_fst.snd.snd.sub
      ((atom j).continuous.measurable.snd.comp ((peek j).continuous.measurable.comp measurable_fst.snd)))
  have mF₀ : Measurable F₀.uncurry := by
    change Measurable (fun z : (T×S C)×X=>R ((arrayJac E (E.symm (z.2,fixedArray j z.1.2))-
      ContinuousLinearMap.id ℝ (A C)) (lift (t z.1.1) (τ₀ z.1))))
    exact R.continuous.measurable.comp ((continuous_fst.clm_apply continuous_snd).measurable.comp
      (((cJac.measurable.comp (hI.continuous.measurable.comp mA)).sub measurable_const).prodMk
        (mLift.comp measurable_fst)))
  have cF₀ (q : T×S C) : Differentiable ℝ (F₀ q) :=
    ((fixedMultiplier_smooth E hE hI R (fixedArray j q.2) (t q.1)).clm_apply contDiff_const).differentiable (by norm_num)
  let : MeasurableSpace (X→L[ℝ]A C) := borel _
  let : BorelSpace (X→L[ℝ]A C) := ⟨rfl⟩
  have mJ := (V0808BorelSpatialJets.fderiv_joint F₀ mF₀ cF₀).comp (measurable_id.prodMk measurable_snd.fst)
  have mW : Measurable costW := Finset.measurable_sum _ (fun i _=>
    (((ContinuousLinearMap.apply ℝ (A C) (std i)).continuous.measurable.comp mJ).norm.pow_const 2))
  exact ⟨mD,mX,mR,mW⟩

#assert_standard_axioms ColdStartV13.V0808GainChronologicalHighScoreBorel.actual
end
end ColdStartV13.V0808GainChronologicalHighScoreBorel
