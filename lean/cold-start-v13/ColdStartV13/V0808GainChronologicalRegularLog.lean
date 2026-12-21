import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainSameSideRegular
import ColdStartV13.V0808GainFixedLengthSideAnalytic
import ColdStartV13.V0808GainMomentumRectangle
import ColdStartV13.V0808GainNativeCanonicalSplit
import ColdStartV13.V0808GainB2IntegratedGeometry

/-! Actual chronological fixed-side Regular inputs, on the original
scheduled phase, actual reduced row and original conditional kernel.
No uniform momentum derivative or lower Gaussian envelope is assumed. -/
namespace ColdStartV13.V0808GainChronologicalRegularLog
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitNativeTraceRead (peek atom)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitTerminalAllNodeFiniteJets (FiniteJet)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitSparePrecisionSpeed (spare_observation_bounds)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitNativeBracketNormalization (fibreMap)
open ColdStartV13.VisitPositionMixedScore (posScore momScore)
open ColdStartV13.V0808GainNativeSplitOrigin (unitRaw)
open ColdStartV13.V0808GainNativeSplitOrigin.Split (contraction lawSource lawSource_prob)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitPhysicalSourceKernels (sourceSparePrior)
open ColdStartV13.V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open ColdStartV13.V0808GainConditionalHaar.SideFibres (retainedSwap retainedSwap_prob)
open ColdStartV13.V0808GainConditionalHaar.RowMass (rowMass)
open ColdStartV13.V0808GainConditionalHaar.NativeConditional (sideTotal)
open ColdStartV13.V0808GainUpperSideThinRelativeDensity (positionOffset)
open ColdStartV13.V0808GainUpperSideThinLog (sidePotential)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitHardPolynomialInputs (C1Poly)
open ColdStartV13.VisitComplementDensity (stdDensity)
open ColdStartV13.V0808CanonicalOldLikelihood (canonical)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length length_pos baseLaw)
open ColdStartV13.ComparisonPhysicalDraws (readBlock frozenImpulse frozenImpulse_lipschitz)
open ColdStartV13.ComparisonMomentStep (beforeNoiseLaw beforeNoiseLaw_probability)
open ColdStartV13.V0808PaidGainHessian (prior)
open ColdStartV13.V0808GainB2IntegratedGeometry (compact_spare spare_sq_le)
open ColdStartV13.VisitGeneralSideFrame (Regular)
open ColdStartV13.VisitGeneralActualEasyRead (ProjectedMark)
open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.V0808InitialSideFrame (gain)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.GaussianSobolev (V)
open scoped ContDiff ENNReal
noncomputable section
variable {d n h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "A" n:max => ArraySpace n d
local notation "S" n:max => State d n
local notation "N" C:max => physicalCount (Data.p C) h+size (Data.p C) h

def logAt (c : ℝ) (f : S n→ℝ) (j : Fin n) (b : A n) (J : X→ℝ) (p : ℝ) : Y→ℝ :=
  let κ := (canonicalSpare j f).comap (fun x : X=>(x,b)) (measurable_id.prodMk measurable_const)
  let B := positionOffset j b f (sideTotal j b f) J
  Function.uncurry (relativeJointLog κ B (absoluteGain c p))

/-- The clock in the original conditioned projected-mark proof is
exactly the clock in the canonical Regular frame, on its live window. -/
theorem clock_eq (c : ℝ) {v p : ℝ} (hv : 10≤v) (hp : 10≤p) :
    time (gain c) v p=ouPrecisionClock c v p := by
  simp only [time,gain,max_eq_right hv,max_eq_right hp,ouPrecisionClock,
    VisitSparePrecisionSpeed.spareLogGain,absoluteGain]

def PointJets (J : X→ℝ) (U : Y→ℝ) : Prop :=
  ContDiff ℝ 4 U ∧ C1Poly (fderiv ℝ U) ∧ ContDiff ℝ 2 (posScore U) ∧ C1Poly (posScore U) ∧
    ∃b>0,∃Ktail≥0,∀z : Y,Real.exp (-J z.1)*(stdDensity z.2*Real.exp (U z))≤
      Ktail*Real.exp (-b*‖z‖^2)

def WindowJets (a v : ℝ) (U : ℝ→Y→ℝ) : Prop :=
  ∃k : ℕ,∃Kwin≥1,∀p∈Icc a v,ContDiff ℝ 3 (momScore (U p)) ∧
    ∀i≤3,∀z : Y,‖iteratedFDeriv ℝ i (momScore (U p)) z‖≤Kwin*(1+‖z‖)^k

/-- Canonical prior, position disintegration, exact lower momentum
readback, and both sets of regularity jets all use the same old phase. -/
theorem nativeWithReadback (C : Data d) (H : C.H=h+1)
    (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction C.p C.H) {s r a v : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (hr : 0<r) (hr₁ : r≤1) (ha : 10≤a)
    (E : S (M C.p h)≃S (M C.p h)) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hPF : Priced E) (hPI : Priced E.symm)
    (hJet : ∀i,FiniteJet i (E : S (M C.p h)→S (M C.p h)) ∧
      FiniteJet i (E.symm : S (M C.p h)→S (M C.p h)))
    (hSp : ∀y,peek (Fin.last (N C)) (E y)=peek (Fin.last (N C)) y)
    (hMove : ∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z)
    (D : A (M C.p h)→L[ℝ]X) (hD : ∀z,D (atom (Fin.last (N C)) z).2=0) :
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ history (step+1)
    let η := physicalCoeffs (H ▸ ζ : Reduction C.p (h+1)) s
    let c := ∑i,(η i)^2
    let ρ := Λ.map Prod.swap
    let M₀ := lawSource id η E ρ (stdGaussian (A (M C.p h)))
    let j := Fin.last (N C)
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    letI : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    letI : IsProbabilityMeasure M₀ :=
      lawSource_prob id measurable_id η E hE.continuous ρ (stdGaussian (A (M C.p h)))
    letI : IsProbabilityMeasure (retainedSwap M₀.fst) := retainedSwap_prob M₀.fst
    0≤c ∧ c≤1/128 ∧
    ∃ f : S (M C.p h)→ℝ,
      (unitRaw ρ η).map E=densityLaw (vol d (M C.p h)) f ∧ TameRatio f 1 ∧
      IsMarkovKernel (canonicalSpare j f) ∧
      (∀ᵐ y ∂M₀.fst,canonicalSpare j f y=
        sourceSparePrior M₀.condKernel (fun _=>c) (contraction η ∘ E.symm) y) ∧
      (∀ᵐ y ∂(retainedSwap M₀.fst).fst,
        (retainedSwap M₀.fst).condKernel y=
          densityLaw volume (fun x=>rowMass j y f x/sideTotal j y f)) ∧
      ∀ y,readBlock j y=0 →
        let J := sidePotential (prior C) (r^2) D y
        let U := logAt c f j y J
        (∀p≥10,PointJets J (U p) ∧ (∀z : Y,momScore (U p) z=
          (precisionGain p*b p j) • observedMark (canonical P ℓ ξ p) p (b p) E (fibreMap j y z)) ∧
          U p=V0808GainUpperSideThinLog.conditionalLog (prior C) (r^2) D j y
            (VisitChartContinuity.obs E (VisitAmbientGainPDE.raw (canonical P ℓ ξ p) (b p)))
            (sideTotal j y (VisitChartContinuity.obs E (VisitAmbientGainPDE.raw (canonical P ℓ ξ p) (b p))))) ∧
        WindowJets a v U := by
  intro ξ Λ η c ρ M₀ j ℓ P b
  have hξ : 0<ξ := by
    change 0<(1/32:ℝ)*Real.sqrt (Precision.m C.A C.k C.κ)
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (Precision.m_pos (by have := C.k16; omega)
      (zero_le_one.trans C.hk)))
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure M₀ := lawSource_prob id measurable_id η E hE.continuous ρ _
  let : IsProbabilityMeasure (retainedSwap M₀.fst) := retainedSwap_prob M₀.fst
  let : IsProbabilityMeasure (phaseLaw C.frame h ξ history step) :=
    (phaseLaw_hasMoment C.frame h ξ history step).1
  obtain ⟨_,hLip⟩ := frozenImpulse_lipschitz C.frame h (history step).1 (history step).2
  let : IsProbabilityMeasure P := beforeNoiseLaw_probability _ _ ℓ hLip
  obtain ⟨hc,hC,f,hUnit,hF,hT,hQ,hν,hPrior,hFinite⟩ :=
    V0808GainNativeCanonicalSplit.actual C.frame h hξ history step C.p1 ζ H hs E hE hI hPF hPI hSp hMove
  have hTcopy := hT
  obtain ⟨_,C₁,A₁,b₁,_,_,hC₁,hA₁,hb₁,_,_,hUp₁,hLow₁,_⟩ := hTcopy
  have hPos₁ (y : S (M C.p h)) : 0<f y :=
    (mul_pos hA₁ (Real.exp_pos _)).trans_le (hLow₁ y)
  have hMarginal := V0808GainConditionalHaar.PositionKernel.actual M₀.fst j f
    hF.continuous hPos₁ hC₁ hb₁ hUp₁ hν
  refine ⟨hc,hC,f,hUnit,hT,hQ,hPrior,hMarginal,?_⟩
  intro y hy J U
  have hk := (V0808CanonicalOldLikelihood.actual C.frame h hξ history step).2
  have hAll (p : ℝ) (hp : 10≤p) :
      PointJets J (U p) ∧ (∀z : Y,momScore (U p) z=
        (precisionGain p*b p j) • observedMark (canonical P ℓ ξ p) p (b p) E (fibreMap j y z)) ∧
      U p=V0808GainUpperSideThinLog.conditionalLog (prior C) (r^2) D j y
        (VisitChartContinuity.obs E (VisitAmbientGainPDE.raw (canonical P ℓ ξ p) (b p)))
        (sideTotal j y (VisitChartContinuity.obs E (VisitAmbientGainPDE.raw (canonical P ℓ ξ p) (b p)))) := by
    obtain ⟨_,_,hTfinite,hNative⟩ := hFinite p hp
    obtain ⟨hkC,hkP,hLaw⟩ := hk p hp
    have hG := (spare_observation_bounds hc hC hp).2.2.1
    change 1/(2*p)≤1-(absoluteGain c p)^2 at hG
    have hG₁ : (absoluteGain c p)^2<1 := by
      have hPos : 0<(1:ℝ)/(2*p) := by positivity
      linarith
    have hβ : precisionGain p≠0 := (Real.sqrt_pos.mpr
      (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
    obtain ⟨hLog,hRead⟩ := V0808GainExactUpperSide.actual M₀.fst j f hT hν E hE hI
      hSp hMove (canonical P ℓ ξ p) hkC hkP (b p) hTfinite hG₁ hβ hNative
      (prior C) (sq_pos_of_pos hr) D hD y hy
    have hEq : U p=V0808GainUpperSideThinLog.conditionalLog (prior C) (r^2) D j y
        (VisitChartContinuity.obs E (VisitAmbientGainPDE.raw (canonical P ℓ ξ p) (b p)))
        (sideTotal j y (VisitChartContinuity.obs E (VisitAmbientGainPDE.raw (canonical P ℓ ξ p) (b p)))) := hLog
    refine ⟨?_,hRead,hEq⟩
    rw [hEq]
    unfold PointJets
    exact (V0808GainFixedLengthSideAnalytic.actual C H history (step+1) ζ hs hp hr hr₁ E hJet
      (canonical P ℓ ξ p) hkC hkP D j y hLaw).2
  refine ⟨hAll,?_⟩
  let α := fun p=>precisionGain p*b p j
  have hα (p : ℝ) (hp : p∈Icc a v) : |α p|≤1 := by
    have hp₀ := ha.trans hp.1
    have hαp : α p=V0808GainB2IntegratedGeometry.spare C ζ s p :=
      compact_spare C.p1 ζ H hs hp₀
    rw [hαp]
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    simpa only [sq_abs,one_pow] using spare_sq_le C ζ s hp₀
  obtain ⟨B,hB,hWindow⟩ := V0808GainMomentumRectangle.relative (v:=v) P (length_pos _ _) hξ ha E
    (fun i=>(hJet i).2) η hC y 3 U α hα
    (fun p hp=>funext (hAll p (ha.trans hp.1)).2.1)
  exact ⟨_,B,hB,hWindow⟩

theorem native (C : Data d) (H : C.H=h+1)
    (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction C.p C.H) {s r a v : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (hr : 0<r) (hr₁ : r≤1) (ha : 10≤a)
    (E : S (M C.p h)≃S (M C.p h)) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hPF : Priced E) (hPI : Priced E.symm)
    (hJet : ∀i,FiniteJet i (E : S (M C.p h)→S (M C.p h)) ∧
      FiniteJet i (E.symm : S (M C.p h)→S (M C.p h)))
    (hSp : ∀y,peek (Fin.last (N C)) (E y)=peek (Fin.last (N C)) y)
    (hMove : ∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z)
    (D : A (M C.p h)→L[ℝ]X) (hD : ∀z,D (atom (Fin.last (N C)) z).2=0) :
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ history (step+1)
    let η := physicalCoeffs (H ▸ ζ : Reduction C.p (h+1)) s
    let c := ∑i,(η i)^2
    let ρ := Λ.map Prod.swap
    let M₀ := lawSource id η E ρ (stdGaussian (A (M C.p h)))
    let j := Fin.last (N C)
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    letI : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    letI : IsProbabilityMeasure M₀ :=
      lawSource_prob id measurable_id η E hE.continuous ρ (stdGaussian (A (M C.p h)))
    letI : IsProbabilityMeasure (retainedSwap M₀.fst) := retainedSwap_prob M₀.fst
    0≤c ∧ c≤1/128 ∧
    ∃ f : S (M C.p h)→ℝ,
      (unitRaw ρ η).map E=densityLaw (vol d (M C.p h)) f ∧ TameRatio f 1 ∧
      IsMarkovKernel (canonicalSpare j f) ∧
      (∀ᵐ y ∂M₀.fst,canonicalSpare j f y=
        sourceSparePrior M₀.condKernel (fun _=>c) (contraction η ∘ E.symm) y) ∧
      (∀ᵐ y ∂(retainedSwap M₀.fst).fst,
        (retainedSwap M₀.fst).condKernel y=
          densityLaw volume (fun x=>rowMass j y f x/sideTotal j y f)) ∧
      ∀ y,readBlock j y=0 →
        let J := sidePotential (prior C) (r^2) D y
        let U := logAt c f j y J
        (∀p≥10,PointJets J (U p) ∧ ∀z : Y,momScore (U p) z=
          (precisionGain p*b p j) • observedMark (canonical P ℓ ξ p) p (b p) E (fibreMap j y z)) ∧
        WindowJets a v U := by
  intro ξ Λ η c ρ M₀ j ℓ P b
  obtain ⟨hc,hC,f,hUnit,hF,hQ,hPrior,hMarg,hLog⟩ :=
    nativeWithReadback (v:=v) C H history step ζ hs hr hr₁ ha E hE hI hPF hPI hJet hSp hMove D hD
  refine ⟨hc,hC,f,hUnit,hF,hQ,hPrior,hMarg,?_⟩
  intro y hy J U
  obtain ⟨hAll,hWindow⟩ := hLog y hy
  exact ⟨fun p hp=>⟨(hAll p hp).1,(hAll p hp).2.1⟩,hWindow⟩

/-- A genuine Regular proof once the two native mark projection and
spatial field properties are plugged in. Only mark data is supplied;
the Gibbs/conditional-log/window hypotheses are derived above. -/
theorem regular {K : Type*} [Fintype K] [DecidableEq K]
    (C : Data d) {r c a v : ℝ} (hr : 0<r) (hr₁ : r≤1) (hc : 0≤c)
    (hc₁ : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (D : A n→L[ℝ]X) (j : Fin n) (y : A n) (f : S n→ℝ)
    [IsMarkovKernel (canonicalSpare j f)] (hf : TameRatio f 1)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hν : ν=densityLaw volume (fun x=>rowMass j y f x/sideTotal j y f))
    (N₀ : X→V K→L[ℝ]X) (hN : ContDiff ℝ 2 N₀) (hNP : C1Poly N₀) (hNC : ∀x,‖N₀ x‖≤1)
    (ψ : Y→V K) (φ : ℝ→Y→V K) (hφM : Measurable (Function.uncurry φ))
    (hφC : ∀p,ContDiff ℝ 2 (φ p)) (hφP : ∀p,C1Poly (φ p))
    (hφB : ∃k : ℕ,∃B≥0,∀p∈Icc a (a+1),∀z,‖fderiv ℝ (φ p) z‖≤B*(1+‖z‖)^k) :
    let J := sidePotential (prior C) (r^2) D y
    let U := logAt c f j y J
    let j2 := (V0808GainSideAnalytic.reference C hr hr₁ D y).1.of_le (by norm_num : (2:ℕ∞ω)≤4)
    let frame := V0808GainSameSideRegular.frame c v j y f ν J j2 N₀ ψ φ
    (∀p≥10,PointJets J (U p)) → WindowJets a v U →
    ProjectedMark frame.ν frame.Hi a (time frame.gain v) frame.ψ frame.φ →
    Regular frame a v (1/8) (1/2) := by
  intro J U j2 frame hU hWindow hProj
  obtain ⟨j4,jP,jDP,jI,jPSD⟩ := V0808GainSideAnalytic.reference C hr hr₁ D y
  unfold PointJets at hU
  unfold WindowJets at hWindow
  exact V0808GainSameSideRegular.fixed hc hc₁ ha hv j y f hf ν hν J j4 jP jDP
    jPSD jI N₀ hN hNP hNC ψ φ hφM hφC hφP hφB hProj hU hWindow

end
end ColdStartV13.V0808GainChronologicalRegularLog
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRegularLog.nativeWithReadback
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRegularLog.native
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRegularLog.regular
