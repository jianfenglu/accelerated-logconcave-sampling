import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808AuxUniformNativeGeometry
import ColdStartV13.V0808GainCompactSourceBridge
import ColdStartV13.V0808GainOldLikelihood
import ColdStartV13.VisitRawFullDensity

/-! The auxiliary gain changes the original spare-attenuation map at a
fixed input measure, not the old phase or the selected address chart.
Its explicit native Haar density and uniform derivative refer to the
very same observed law. The spare may move in the draw, not in E. -/
namespace ColdStartV13.V0808AuxUniformExactDensity
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitSparePhysical (precisionGain basis spareGain)
open ColdStartV13.VisitSpareAttenuation (attenuateSample)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitChartDivergence (push div)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.V0808UniformGainColumn (scaledReduction uniformRetained uniformDirection)
open ColdStartV13.V0808GainNativeTangents (compactPath db)
open ColdStartV13.VisitCoefficientPhysicalPath (tangent)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ContDiff
noncomputable section
variable {d grid h : ℕ} {r L : ℝ}
local notation "X" => Space d
local notation "A" => ArraySpace (M grid h) d
local notation "S" => State d (M grid h)
local notation "Y" => ArraySpace (Total grid (h+1)+1) d

/-- The actual tagged old momentum and the literal independent Gaussian
array and spare noise, in the implementation's fixed argument order. -/
def originalDraw (ζ : Reduction grid (h+1)) (s p : ℝ) (w : (X×X)×(A×X)) : S :=
  let e := spareCompletion (physicalCoeffs ζ s)
  let j := Fin.last (physicalCount grid h+size grid h)
  let a := spareGain e j (precisionGain p)
  (w.1.1,attenuateSample (lift e) (lift (basis j)) a (Real.sqrt (1-a^2)) w.1.2 w.2)

theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hg : 1≤grid)
    (ζ : Reduction grid (h+1)) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (u : Icc (0:ℝ) 1) (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z)
    (hK : (momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let β := precisionGain p
    let a := uniformRetained ζ s
    let c := compactPath p a
    let dc := db p (tangent β (a u) (uniformDirection ζ s))
    let f := fun w=>obs E (raw k (c w))
    let b := push E (VisitAmbientGainPDE.full k (c u) dc)
    let ρ := observed Λ (scaledReduction ζ u) s p rfl E
    ρ=(Λ.prod ((stdGaussian A).prod (stdGaussian X))).map (E ∘ originalDraw (scaledReduction ζ u) s p) ∧
    ρ=densityLaw (vol d (M grid h)) (f u) ∧
    ∀ y, HasDerivAt (fun w=>Real.log (f w y)) (-div b y-fderiv ℝ (Real.log ∘ f u) y (b y)) (u:ℝ) := by
  intro β a c dc f b ρ
  let η := scaledReduction ζ u
  have hLit : c u=column η s p := (V0808GainNativeTangents.auxiliary hg ζ hs hp u).2.1
  have hDer : ∀ i,HasDerivAt (fun w=>c w i) (dc i) (u:ℝ) :=
    (V0808GainNativeTangents.auxiliary hg ζ hs hp u).2.2
  have hDraw : ρ=(Λ.prod ((stdGaussian A).prod (stdGaussian X))).map
      (E ∘ originalDraw η s p) :=
    V0808GainCompactSourceBridge.common_spare Λ hg η rfl hs hp E hE.continuous
  let Q := lift (d:=d) (c u)
  let F : S→ℝ := fun z=>k (WithLp.toLp 2 (z.1,Q.adjoint z.2))
  have hF (z : S) : 0<F z := hkP _
  let R := (ContinuousLinearMap.fst ℝ X A).prod
    (Q.adjoint.comp (ContinuousLinearMap.snd ℝ X A))
  have hReg : ContDiff ℝ 2 F :=
    (hk.comp (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff).comp R.contDiff
  let σ := observed Λ η s p rfl (id : S→S)
  have hσ : σ=densityLaw ((stdGaussian X).prod (stdGaussian A)) F := by
    change observed Λ η s p rfl (id : S→S)=
      densityLaw ((stdGaussian X).prod (stdGaussian A))
        (fun z : S=>k (WithLp.toLp 2 (z.1,(lift (d:=d) (c u)).adjoint z.2)))
    rw [hLit]
    exact V0808GainCompactSourceBridge.raw_density Λ hg η rfl hs hp k hk.continuous.measurable hK
  have hAbs : σ=densityLaw (vol d (M grid h)) (raw k (c u)) :=
    hσ.trans (VisitRawFullDensity.fixed_ambient_density F hReg hF).1
  have hMap : ρ=σ.map E := by
    let K : X×Y→S := take (grid:=grid) (h:=h) rfl
    have hT : Measurable K := measurable_take (grid:=grid) (d:=d) rfl
    change (wide Λ η s p).map (E ∘ K)=((wide Λ η s p).map K).map E
    exact (Measure.map_map hE.continuous.measurable hT).symm
  refine ⟨hDraw,?_,?_⟩
  · let _ : (vol d (M grid h)).IsAddHaarMeasure := by unfold vol; infer_instance
    obtain ⟨hRaw,hPos⟩ := raw_jets k hk hkP (c u)
    rw [hMap,hAbs]
    exact (VisitFullArrayChart.positive_C2_density_of_chart
      (vol d (M grid h)) E hE hI (raw k (c u)) hRaw hPos).1
  · exact VisitAmbientGainPDE.observed_gain_strong k hk hkP c dc u hDer
      (V0808AuxUniformNativeGeometry.perpendicular hg ζ hs hp u)
      E (hE.of_le (by norm_num)) (hI.of_le (by norm_num))

/-- Fixed exact history and scalar pair; select the observed likelihood once
before choosing the selected native chart or the auxiliary parameter. -/
theorem scheduled (F : Frame grid r L X) (hg : 1≤grid) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) :
    let Λ := phaseLaw F h ξ history (step+1)
    let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F h ξ history (step+1)).1
    ∃ k : ℝ→Joint X→ℝ, ∀ p,10≤p →
      ∀ (E : S≃S),ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm →
        ∀ (ζ : Reduction grid (h+1)) (g₁ g₂ : ℝ) (u : Icc (0:ℝ) 1),
        let s := VisitOuterArithmetic.sampleLength (1/16) g₁ g₂
        let c := compactPath p (uniformRetained ζ s)
        let v := tangent (precisionGain p) (uniformRetained ζ s u) (uniformDirection ζ s)
        let f := fun w=>obs E (raw (k p) (c w))
        let b := push E (VisitAmbientGainPDE.full (k p) (c u) (db p v))
        let ρ := observed Λ (scaledReduction ζ u) s p rfl E
        ρ=(Λ.prod ((stdGaussian A).prod (stdGaussian X))).map (E ∘ originalDraw (scaledReduction ζ u) s p) ∧
        ρ=densityLaw (vol d (M grid h)) (f u) ∧
        ∀ y, HasDerivAt (fun w=>Real.log (f w y)) (-div b y-fderiv ℝ (Real.log ∘ f u) y (b y)) (u:ℝ) := by
  intro Λ hΛ
  let : IsProbabilityMeasure Λ := hΛ
  obtain ⟨k,hk⟩ := V0808GainOldLikelihood.actual F h hξ history step
  refine ⟨k,?_⟩
  intro p hp E hE hI ζ g₁ g₂ u
  obtain ⟨hK,hP,hLaw⟩ := hk p hp
  exact actual Λ hg ζ (VisitGaussianDirection.sampleLength_small g₁ g₂) hp u E hE hI (k p) hK hP hLaw

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808AuxUniformExactDensity.actual
#print axioms scheduled
#assert_standard_axioms ColdStartV13.V0808AuxUniformExactDensity.scheduled
end
end ColdStartV13.V0808AuxUniformExactDensity
