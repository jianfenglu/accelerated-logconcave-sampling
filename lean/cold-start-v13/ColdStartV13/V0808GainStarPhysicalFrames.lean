import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarHeldWitness
import ColdStartV13.V0808GainStarSpareBinding
import ColdStartV13.V0808GainStarActualLogJets
import ColdStartV13.V0808GainStarAffineAnalytic
import ColdStartV13.ParametricRetainedLikelihood

/-! Construct both regular paired rows from literal native side data.
The analytic geometric inputs below describe only the fixed held
coefficients. No signed-price, lower integrability, or ad hoc replacement
observation law is assumed. -/
namespace ColdStartV13.V0808GainStarPhysicalFrames
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open GaussianSobolev (V)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M size not_spare)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom peek)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackWholeTreePhysicalRadius (physicalRadius bounds)
open VisitPhysicalDiagonalMark (scale)
open VisitNativeAugmentedTest (intoN)
open V0808GainNativeHighCostSplit (fixedMultiplier)
open V0808GainUniformPhysicalTangent (test)
open V0808UniformGainColumn (scaledReduction)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808PaidGainHessian (prior)
open VisitFiniteGaussianProjection (TameRatio)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainConditionalHaar.NativeConditional (sideTotal)
open V0808GainConditionalHaar.RowMass (rowMass rowMass_continuous)
open V0808GainConditionalHaar.SideObservation (observeKernel observeKernel_markov)
open V0808GainPhysicalSplitHaar (retainedBase spareDensity)
open V0808GainPhysicalSplitMap (split)
open V0808GainUpperSideThinLog (sidePotential)
open V0808GainUpperSideThinRelativeDensity (positionOffset)
open V0808GainStarRegularFrames (LogJets affine)
open V0808GainStarAffineAnalytic (clampedScore)
open V0808GainStarHeldWitness (mat₁ mat₂ off₁ off₂ ψ₀ ψ₁ ψ₂)
open V0808GainStarPairedProjection (normalized)
open V0808InitialSideFrame (gain)
open VisitGeneralSideFrame (Frame Regular)
open VisitGeneralActualEasyRead (ProjectedMark)
open VisitGeneralGainClock (time)
open VisitHardPolynomialInputs (C1Poly)
open VisitMomentumRegression (absoluteGain)
open VisitSparePhysical (precisionGain)
open VisitSparePrecisionSpeed (spareVariance)
open VisitRetainedLikelihoodBridge (relativeJointLog)
open VisitPositionMixedScore (momScore momScore_eq_gradient)
open VisitTerminalWindowTotalize (clip_eq)
open V0808GainSameSideRegular (frame)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitJointPhaseWhite (Joint)
open VisitObservedPhaseWhite (momentumObservedLaw)
open V0808GainNativeSplitOrigin (unitRaw)
open VisitComplementDensity (stdDensity)
open ScheduledComparisonLaw (phaseLaw)
open ComparisonPhysicalDraws (readBlock)
open RelativeDeBruijn (densityLaw)
open scoped ContDiff Gradient ENNReal BigOperators ProbabilityTheory MeasureTheory
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "K" C:max => (Fin (M (Data.p C) h)×Fin d)
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "j" C:max => Fin.last (physicalCount (Data.p C) h+size (Data.p C) h)

private theorem replace_window (ν : Measure X) (Hi : Kernel X X) [IsMarkovKernel Hi]
    {a : ℝ} {t : ℝ→ℝ} {z : Y→X} {f g : ℝ→Y→X}
    (h : ProjectedMark ν Hi a t z f) (hfg : ∀p∈Icc a (a+1),f p=g p) :
    ProjectedMark ν Hi a t z g := by
  refine ⟨h.highMeas,h.highL2,?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc,h.fibreCont] with p hp hp'
    rw [←hfg p hp]
    exact hp'
  · filter_upwards [ae_restrict_mem measurableSet_Icc,h.condExp] with p hp hp'
    rw [←hfg p hp]
    exact hp'

set_option maxHeartbeats 2000000 in
private theorem joint_measurable {d : ℕ} (κ : Kernel (Space d) (Space d)) [IsMarkovKernel κ]
    (B : Space d→ℝ) (hB : Measurable B) (c : ℝ) :
    Measurable (Function.uncurry (fun p=>Function.uncurry (relativeJointLog κ B (absoluteGain c p)))) := by
  let F : Kernel (ℝ×Space d) (Space d) := κ.comap (Prod.snd : ℝ×Space d→Space d) measurable_snd
  let : IsMarkovKernel F := by dsimp [F]; infer_instance
  let g := fun w : ℝ×Space d=>absoluteGain c w.1
  let E := fun w : ℝ×(Space d×Space d)=>((w.1,w.2.1),w.2.2)
  have hg : Measurable g := by unfold g absoluteGain spareVariance; fun_prop
  have hE : Measurable E := by unfold E; fun_prop
  have hm := ParametricRetainedLikelihood.parametric_ell_measurable F hg
  have hPos : Measurable (fun w : ℝ×(Space d×Space d) => B w.2.1) :=
    hB.comp (measurable_fst.comp measurable_snd)
  have hEll : Measurable (fun w : ℝ×(Space d×Space d) =>
      RetainedWarmLikelihood.ell (κ w.2.1) (absoluteGain c w.1) w.2.2) := by
    simpa only [Function.comp_def,E,F,g,Kernel.comap_apply] using hm.comp hE
  change Measurable (fun w : ℝ×(Space d×Space d) =>
    B w.2.1+RetainedWarmLikelihood.ell (κ w.2.1) (absoluteGain c w.1) w.2.2)
  exact hPos.add hEll

structure HeldJet {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    («A» : Space d→Space d→L[ℝ]U) (b : Space d→U) : Prop where
  mat2 : ContDiff ℝ 2 «A»
  off2 : ContDiff ℝ 2 b
  matP : C1Poly «A»
  offP : C1Poly b
  bound : ∃R : ℝ,∀x,‖«A» x‖≤R

/-- For one retained side, this builds the actual same-law pair, with
exact native high and low affine marks. The C2/polynomial matrix data
are fixed geometry, independent of precision and of the signed cost. -/
theorem actual (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c₀ : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c₀)
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hRead : ∀y,peek (j C) (E y)=peek (j C) y)
    (hShift : ∀y o,E (y+atom (j C) o)=E y+atom (j C) o)
    (hist : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1)
    {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    {a v : ℝ} (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (k : ℝ→Joint X→ℝ)
    (f₁ : S C→ℝ) (hf₁ : TameRatio f₁ 1) [IsMarkovKernel (canonicalSpare (j C) f₁)]
    (ν : Measure (S C)) [IsProbabilityMeasure ν]
    (hν : ν=(retainedBase (j C)).withDensity (V0808GainSameLawFibre.mass volume (spareDensity (j C) f₁)))
    (side : A C) (hSide : readBlock (j C) side=0) (νa : Measure X) [IsProbabilityMeasure νa]
    (hνa : νa=densityLaw volume (fun x=>rowMass (j C) side f₁ x/sideTotal (j C) side f₁)) :
    let ζθ := scaledReduction ζ θ
    let η := physicalCoeffs ζθ s
    let m := ∑i,(η i)^2
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ hist (step+1)
    let r := Real.sqrt (3/4:ℝ)
    let D := (lift (d:=d) c₀).adjoint
    let J := sidePotential (prior C) (r^2) D side
    let R := (scale (d:=d) (physicalRadius C.q) (fun i=>(bounds C.frame i).1.ne')).toContinuousLinearMap
    let N₂ := intoN (fixedMultiplier E R side (test ζ s))
    let A₁ := mat₁ C E ζ θ s side
    let A₂ := mat₂ C E ζ θ s side
    let b₁ := off₁ C E c₀ ζ s side
    let b₂ := off₂ C E c₀ side
    let κ := (canonicalSpare (j C) f₁).comap (fun x : X=>(x,side)) (measurable_id.prodMk measurable_const)
    let Hi := observeKernel κ (absoluteGain m v)
    letI := observeKernel_markov κ (absoluteGain m v)
    let zHi := fun y=>ψ₀ C E ζ θ (k v) s v (side,y)
    let zPhysical := fun p y=>ψ₀ C E ζ θ (k p) s p (side,y)
    let U := fun p=>Function.uncurry (relativeJointLog κ
      (positionOffset (j C) side f₁ (sideTotal (j C) side f₁) J) (absoluteGain m p))
    let zLo := clampedScore m a v U
    let jC := (V0808GainSideAnalytic.reference C (Real.sqrt_pos.mpr (by norm_num : 0<(3/4:ℝ)))
      (Real.sqrt_le_one.mpr (by norm_num : (3/4:ℝ)≤1)) D side).1
    let F₁ := frame m v (j C) side f₁ νa J (jC.of_le (by norm_num))
      (fun _=>ContinuousLinearMap.id ℝ X) (affine A₁ b₁ zHi) (fun p=>affine A₁ b₁ (zLo p))
    let F₂ := frame m v (j C) side f₁ νa J (jC.of_le (by norm_num))
      N₂ (affine A₂ b₂ zHi) (fun p=>affine A₂ b₂ (zLo p))
    (unitRaw (Λ.map Prod.swap) η).map E=densityLaw (vol d (M C.p h)) f₁ →
    (∀p,10≤p→
      let b := column ζθ s p
      let f := obs E (raw (k p) b)
      ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p) ∧
      TameRatio f 1 ∧ (densityLaw (vol d (M C.p h)) f).map (split (j C))=
        ν ⊗ₘ observeKernel (canonicalSpare (j C) f₁) (absoluteGain m p)) →
    HeldJet A₁ b₁ → HeldJet A₂ b₂ →
    ContDiff ℝ 2 N₂ → C1Poly N₂ → (∀x,‖N₂ x‖≤1) →
    Continuous zHi → MemLp zHi 2 (νa ⊗ₘ Hi) →
    MemLp (fun y=>ψ₁ C E c₀ ζ θ (k v) s v (side,y)) 2 (νa ⊗ₘ Hi) →
    MemLp (fun y=>ψ₂ C E c₀ ζ θ (k v) s v (side,y)) 2 (νa ⊗ₘ Hi) →
    Regular F₁ a v (1/8) (1/2) ∧ Regular F₂ a v (1/8) (1/2) ∧
      F₁.μ=νa ⊗ₘ Hi ∧ F₂.μ=νa ⊗ₘ Hi ∧
      (∀p∈Icc a (a+1),zLo p=zPhysical p) ∧
      (∀p∈Icc a (a+1),F₁.φ p=(fun y=>ψ₁ C E c₀ ζ θ (k p) s p (side,y)) ∧
        F₂.φ p=(fun y=>ψ₂ C E c₀ ζ θ (k p) s p (side,y))) := by
  intro ζθ η m ξ Λ r D J R N₂ A₁ A₂ b₁ b₂ κ Hi zHi zPhysical U zLo jC F₁ F₂
    hUnit hFinite h₁ h₂ hN hNP hN₁ hzC hzM hψ₁ hψ₂
  let : IsMarkovKernel κ := by unfold κ; infer_instance
  let : IsMarkovKernel Hi := observeKernel_markov κ (absoluteGain m v)
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  have hR : 0<r := Real.sqrt_pos.mpr (by norm_num)
  have hR₁ : r≤1 := Real.sqrt_le_one.mpr (by norm_num)
  have hStarCoeff : c₀=V0808GainStarPreshearPayoff.starCoeff C.p h := hStar.choose_spec.2.1
  have hD : ∀u,D (atom (j C) u).2=0 := by
    intro u
    change (lift c₀).adjoint (atom (j C) u).2=0
    rw [hStarCoeff,V0808GainStarPreshearPayoff.adjoint (atom (j C) u),VisitNativeTraceRead.peek_atom,
      ite_eq_right (not_spare none),smul_zero]
  have hm : 0≤m := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hm' : m≤1/128 := by
    change VisitCoefficientPhysicalPath.mass (physicalCoeffs ζθ s)≤_
    rw [physical_mass]
    exact (VisitCoefficientPhysicalPath.retained_mass C.p1 ζθ s).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 2) (by norm_num : 0≤(2:ℝ))).trans (by norm_num))
  have hav : a≤v := by linarith only [hv.1]
  have hv₀ : 10≤v := ha.trans hav
  have hJets : LogJets J U a v := V0808GainStarActualLogJets.actual C H E c₀ hStar hist step ζθ hs
    f₁ hf₁ ν side (j C) hSide hRead hShift D hD hR hR₁ ha hav k hUnit hν hFinite
  have hM : Measurable (Function.uncurry U) := by
    obtain ⟨hF,F,B,b,_,_,hF₀,hB₀,hb,_,_,hu,hl,_⟩ := hf₁
    have hP (y : S C) : 0<f₁ y := (mul_pos hB₀ (Real.exp_pos _)).trans_le (hl y)
    have hRow := rowMass_continuous (j C) side f₁ hF.continuous hP hF₀ hb hu
    exact joint_measurable κ _ ((hRow.measurable.div_const _).log.add jC.continuous.measurable) m
  have hMatch (p : ℝ) (hp : 10≤p) :
      normalized κ (Real.sqrt (1-m)) (absoluteGain m p)=zPhysical p := by
    obtain ⟨hk,hkP,_,hT,hNative⟩ := hFinite p hp
    exact (V0808GainStarSpareBinding.actual C.p1 ζθ hs hp ν f₁ hf₁ hν E hE hI
      hRead hShift (k p) hk hkP (prior C) (sq_pos_of_pos hR) D hD side hSide hT hNative).2
  have hZ (p : ℝ) (hp : p∈Icc a v) : zLo p=zPhysical p := by
    have hp₀ := ha.trans hp.1
    have hScaleRoot : √(spareVariance m p)=Real.sqrt (1-m)*absoluteGain m p := by
      unfold absoluteGain
      have hz : 0<Real.sqrt (1-m) := Real.sqrt_pos.mpr (by linarith)
      rw [←mul_div_assoc,mul_div_cancel_left₀ _ hz.ne']
    rw [←hMatch p hp₀]
    funext y
    change (√(spareVariance m (VisitTerminalWindowTotalize.clip a v p)))⁻¹ •
      momScore (U (VisitTerminalWindowTotalize.clip a v p)) y=_
    rw [clip_eq hp,hScaleRoot,normalized]
    apply congrArg (fun z : X=>(Real.sqrt (1-m)*absoluteGain m p)⁻¹ • z)
    rw [momScore_eq_gradient (U p) y
      (((hJets.fixed p hp₀).1.differentiable (by norm_num)) y)]
    change gradient (fun o=>positionOffset (j C) side f₁ (sideTotal (j C) side f₁) J y.1+
      RetainedWarmLikelihood.ell (κ y.1) (absoluteGain m p) o) y.2=_
    unfold gradient
    rw [fderiv_const_add]
  have hHigh : normalized κ (Real.sqrt (1-m)) (gain m v)=zHi := by
    rw [gain,max_eq_right hv₀]
    exact hMatch v hv₀
  have hHi : observeKernel κ (gain m v)=Hi := by
    rw [gain,max_eq_right hv₀]
  let : IsMarkovKernel (observeKernel κ (gain m v)) := observeKernel_markov κ (gain m v)
  have hP : ProjectedMark νa (observeKernel κ (gain m v)) a
      (time (gain m) v) zHi (fun p=>normalized κ (Real.sqrt (1-m)) (gain m p)) := by
    rw [←hHigh]
    apply V0808GainStarSpareBinding.project νa κ hm hm' ha hv
    · change StronglyMeasurable (normalized κ (Real.sqrt (1-m)) (gain m v))
      rw [hHigh]
      exact hzC.stronglyMeasurable
    · change MemLp (normalized κ (Real.sqrt (1-m)) (gain m v)) 2
        (νa ⊗ₘ observeKernel κ (gain m v))
      rw [hHigh,hHi]
      exact hzM
  have hLo : ∀p∈Icc a (a+1),normalized κ (Real.sqrt (1-m)) (gain m p)=zLo p := by
    intro p hp
    rw [gain,max_eq_right (ha.trans hp.1),hMatch p (ha.trans hp.1)]
    exact (hZ p ⟨hp.1,by linarith only [hv.1,hp.2]⟩).symm
  have hProjected := replace_window νa (observeKernel κ (gain m v)) hP hLo
  obtain ⟨hZm,hZC,hZP⟩ := V0808GainStarAffineAnalytic.score_fields hm hm' ha hav J U hM hJets
  have hI₁ : MemLp (affine A₁ b₁ zHi) 2 (νa ⊗ₘ observeKernel κ (gain m v)) := by
    rw [hHi]
    exact hψ₁
  have hI₂ : MemLp (affine A₂ b₂ zHi) 2 (νa ⊗ₘ observeKernel κ (gain m v)) := by
    rw [hHi]
    exact hψ₂
  have hAff₁ := V0808GainStarAffineAnalytic.mark νa (observeKernel κ (gain m v)) a zHi zLo
    A₁ b₁ h₁.mat2 h₁.off2 h₁.matP h₁.offP h₁.bound hZm hZC hZP hI₁
  have hAff₂ := V0808GainStarAffineAnalytic.mark νa (observeKernel κ (gain m v)) a zHi zLo
    A₂ b₂ h₂.mat2 h₂.off2 h₂.matP h₂.offP h₂.bound hZm hZC hZP hI₂
  obtain ⟨hF₁,hF₂,_,_,_⟩ := V0808GainStarRegularFrames.fixed C hR hR₁ hm hm' ha hv
    (j C) side f₁ hf₁ νa hνa D zHi zLo A₁ b₁ A₂ b₂ N₂ hN hNP hN₁ hProjected hJets hAff₁ hAff₂
  have hPhys (p : ℝ) (hp : p∈Icc a (a+1)) : zLo p=zPhysical p :=
    hZ p ⟨hp.1,by linarith only [hv.1,hp.2]⟩
  refine ⟨hF₁,hF₂,?_,?_,hPhys,?_⟩
  · change νa ⊗ₘ observeKernel κ (gain m v)=_
    rw [hHi]
  · change νa ⊗ₘ observeKernel κ (gain m v)=_
    rw [hHi]
  · intro p hp
    change affine A₁ b₁ (zLo p)=_ ∧ affine A₂ b₂ (zLo p)=_
    rw [hPhys p hp]
    exact ⟨rfl,rfl⟩

end
end ColdStartV13.V0808GainStarPhysicalFrames
#assert_standard_axioms ColdStartV13.V0808GainStarPhysicalFrames.actual
#print axioms ColdStartV13.V0808GainStarPhysicalFrames.actual
