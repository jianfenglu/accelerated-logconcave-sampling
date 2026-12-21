import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainNativeSplitOrigin
import ColdStartV13.V0808CanonicalOldLikelihood
import ColdStartV13.VisitTerminalUnitSource
import ColdStartV13.VisitObservedPhaseTwoSided
import ColdStartV13.VisitTameChartDensity
import ColdStartV13.VisitActualRawGaussianBounds

/-! Literal compact Haar densities for the original unattenuated tape
and finite precision. The finite density has the exact k used by the
compact score, not just an arbitrary a.e. version. -/
namespace ColdStartV13.V0808GainNativeHaarOrigin
namespace Iso
open Set Finset ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open ColdStartV13.VisitCoefficientPhysicalPath (mass retained_mass)
open private precisionGain_bounds column_geometry from ColdStartV13.VisitSparePhysical
noncomputable section
variable {d grid h : ℕ}
local notation "X" => Space d

/-- Isometric normalized read of the deterministic-length compact
original rank-one coefficient, including the true spare. -/
theorem actual (hg : 1≤grid) (ζ : Reduction grid (h+1))
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let Q := lift (d:=d) (column ζ s p)
    Q.adjoint.comp Q = ContinuousLinearMap.id ℝ X := by
  intro Q
  let η := physicalCoeffs ζ s
  let e := spareCompletion η
  let β := precisionGain p
  let j := Fin.last (VisitActualTraceSlots.physicalCount grid h+VisitStackAuxiliaryFullLabels.size grid h)
  have hη : mass η≤1/128 := by
    change mass (physicalCoeffs ζ s)≤1/128
    rw [physical_mass]
    exact (retained_mass hg ζ s).trans (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  have h₁ : mass η≤1 := hη.trans (by norm_num)
  have hR0 : 0<1-mass η := by linarith
  have he : e j=√(1-mass η) := @Fin.snoc_last _ (fun _=>ℝ) _ η
  have hSp : 0<e j := he ▸ Real.sqrt_pos.2 hR0
  have hRlo : 127/128≤(e j)^2 := by rw [he,Real.sq_sqrt hR0.le];linarith
  obtain ⟨hβ,hβlo,hβhi⟩ := precisionGain_bounds hp
  have hLow : 1-(e j)^2≤β^2 := by dsimp [β];linarith
  obtain ⟨_,hCol⟩ := column_geometry e j β (spareCompletion_unit η h₁) hSp hLow hβhi hβ
  exact lift_isometry _ hCol

end

end Iso
end ColdStartV13.V0808GainNativeHaarOrigin

namespace ColdStartV13.V0808GainNativeHaarOrigin
open Set MeasureTheory ProbabilityTheory WithLp Real ContinuousLinearMap
open scoped ContDiff ENNReal
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalUnitSource (unit_law)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos stdDensity_contDiff)
open ColdStartV13.VisitRankOneGaussian (replaceProjection)
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw observeMomentum latentWhite physical_observation_variance)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitRawFullDensity (fixed_ambient_density)
open ColdStartV13.VisitActualRawGaussianBounds (ambient_gradient_ratio)
open ColdStartV13.VisitAmbientGaussianBounds (ambient_two_sided)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitTameChartDensity (tame_density_after_priced_chart)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion spareCompletion_unit)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open ColdStartV13.VisitCoefficientPhysicalPath (mass retained_mass)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.V0808GainNativeSplitOrigin (unitRaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonMomentStep (beforeNoiseLaw)
open ColdStartV13.ComparisonPhysicalDraws (frozenImpulse)
open ColdStartV13.V0808CanonicalOldLikelihood (canonical canonical_eq noise)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
variable {d n g h H rows : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n
local notation "N" => VisitActualTraceSlots.physicalCount g h+VisitStackAuxiliaryFullLabels.size g h+1

/-- Generic exact lift of a named phase Haar density through the literal
isometric array read. Both Haar and all tame bounds have the same f. -/
theorem lift_phase (μ : Measure (X×X)) [IsProbabilityMeasure μ]
    (b : Fin n→ℝ) (hQ : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X)
    (f : Joint X→ℝ) (hμ : μ.map (WithLp.toLp 2)=densityLaw volume f)
    (hf : ContDiff ℝ 2 f) (hp : ∀y,0<f y)
    {C c B e D : ℝ} (hC : 0<C) (hc : 0<c) (hB : 0<B) (he : 0<e) (hD : 0<D)
    (hUpper : ∀y,f y≤C*exp (-c*‖y‖^2)) (hLower : ∀y,B*exp (-e*‖y‖^2)≤f y)
    (hRat : ∀y,‖fderiv ℝ f y‖≤D*(1+‖y‖)*f y) :
    let k := fun y : Joint X=>f y/stdDensity y
    ((μ.prod (stdGaussian A)).map (fun z : (X×X)×A=>
      (z.1.1,replaceProjection (lift b) z.1.2 z.2)))=densityLaw (vol d n) (raw k b) ∧
      ContDiff ℝ 2 (raw k b) ∧ TameRatio (raw k b) 1 := by
  intro k
  let Q := lift (d:=d) b
  let T := readL (d:=d) b
  let kk := fun x : S=>f (T x)/stdDensity (T x)
  have hkk : ContDiff ℝ 2 kk := (hf.comp T.contDiff).div (stdDensity_contDiff.comp T.contDiff)
    (fun x=>(stdDensity_pos _).ne')
  have hkkp (x : S) : 0<kk x := div_pos (hp _) (stdDensity_pos _)
  have hId : HasLaw (id : A→A) (stdGaussian A) (stdGaussian A) :=
    ⟨measurable_id.aemeasurable,Measure.map_id⟩
  have h := unit_law μ (stdGaussian A) id measurable_id hId Q hQ f hf hμ
  obtain ⟨H₀,H₂,_⟩ := fixed_ambient_density kk hkk hkkp
  obtain ⟨C',c',B',b',hC',hc',hB',hb',hUp',hLow'⟩ := ambient_two_sided Q hQ f hC hc hB he hUpper hLower
  obtain ⟨D',hD',hGrad'⟩ := ambient_gradient_ratio Q hQ f hf hp hD.le hRat
  refine ⟨h.trans H₀,H₂,⟨H₂.of_le (by norm_num),C',B',c',b',D',hC',hB',hc',hb',hD'.le,hUp',hLow',?_⟩⟩
  intro y
  rw [pow_one]
  exact hGrad' y

theorem unit_orientation (μ : Measure (X×X)) [SFinite μ] (η : Fin n→ℝ) :
    unitRaw (μ.map Prod.swap) η =
      (μ.prod (stdGaussian (ArraySpace (n+1) d))).map
        (fun z : (X×X)×ArraySpace (n+1) d=>
          (z.1.1,replaceProjection (lift (spareCompletion η)) z.1.2 z.2)) := by
  let Arr := ArraySpace (n+1) d
  let U := fun z : (X×X)×Arr=>(z.1.2,replaceProjection (lift (spareCompletion η)) z.1.1 z.2)
  let H : (X×X)×Arr→(X×X)×Arr := Prod.map Prod.swap id
  have hU : Measurable U := by unfold U replaceProjection; fun_prop
  have hH : Measurable H := measurable_swap.prodMap measurable_id
  have hh : (μ.map Prod.swap).prod (stdGaussian Arr)=(μ.prod (stdGaussian Arr)).map H := by
    simpa only [Measure.map_id] using (Measure.map_prod_map μ (stdGaussian Arr) measurable_swap
      (measurable_id : Measurable (id : Arr→Arr)))
  change ((μ.map Prod.swap).prod (stdGaussian Arr)).map U=_
  exact (congrArg (fun σ : Measure ((X×X)×Arr)=>σ.map U) hh).trans
    (Measure.map_map hU hH)

/-- Actual beta=1 density f₁ for compact_fold, from the original phase
with no extra observation and no replacement prior. -/
theorem unit (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep : ℕ) (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1)
    (E : State d (n+1)≃State d (n+1)) (hE : ContDiff ℝ 3 E)
    (hI : ContDiff ℝ 3 E.symm) (hPF : Priced E) (hPI : Priced E.symm) :
    let Λ := phaseLaw F depth ξ history (jstep+1)
    ∃ f : State d (n+1)→ℝ, (unitRaw (Λ.map Prod.swap) η).map E=
      densityLaw (vol d (n+1)) f ∧ ContDiff ℝ 2 f ∧ TameRatio f 1 := by
  intro Λ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  have h1 : momentumObservedLaw Λ 1 (√(1-(1:ℝ)^2))=Λ := by
    rw [show √(1-(1:ℝ)^2)=0 by norm_num,momentumObservedLaw]
    have he : observeMomentum (E:=X) 1 0=Prod.fst := by funext z; simp [observeMomentum]
    rw [he,measurePreserving_fst.map_eq]
  have hTwo := VisitObservedPhaseTwoSided.actual_observed_two_sided F depth hξ history jstep
    (β:=1) zero_le_one le_rfl
  dsimp only at hTwo
  rw [show momentumObservedLaw (phaseLaw F depth ξ history (jstep+1)) 1
      (√(1-(1:ℝ)^2))=Λ from h1] at hTwo
  obtain ⟨f,hf,hC,hP,⟨D,hD,hRat⟩,C,c,B,e,hC₀,hc,hB,he,hUp,hLow⟩ :
    ∃ f : Joint X→ℝ, Λ.map (WithLp.toLp 2)=densityLaw volume f ∧ ContDiff ℝ 2 f ∧
      (∀y,0<f y) ∧ (∃ D>0,∀y,‖fderiv ℝ f y‖≤D*(1+‖y‖)*f y) ∧
      ∃ C c B e : ℝ,0<C ∧ 0<c ∧ 0<B ∧ 0<e ∧
        (∀y,f y≤C*exp (-c*‖y‖^2)) ∧ (∀y,B*exp (-e*‖y‖^2)≤f y) := ⟨_,hTwo⟩
  have hQ := lift_isometry (d:=d) (spareCompletion η) (spareCompletion_unit η hη)
  obtain ⟨hRaw,hRawC,hRawT⟩ := lift_phase Λ (spareCompletion η) hQ f hf hC hP hC₀ hc hB he hD hUp hLow hRat
  rw [unit_orientation,hRaw]
  let : (vol d (n+1)).IsAddHaarMeasure := by unfold vol; infer_instance
  exact ⟨_,tame_density_after_priced_chart (vol d (n+1)) E hE hI hPF hPI _ hRawC hRawT⟩

/-- True finite compact density, with exactly the original named
white likelihood and exact last spare coefficient at p. -/
theorem finite (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep : ℕ) (hg : 1≤g) (ζ : Reduction g H) (hH : H=h+1)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (E : State d N≃State d N) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hPF : Priced E) (hPI : Priced E.symm) :
    let Λ := phaseLaw F depth ξ history (jstep+1)
    let b := column (hH ▸ ζ : Reduction g (h+1)) s p
    let ℓ := length (history jstep).1 (history jstep).2
    let P := beforeNoiseLaw (phaseLaw F depth ξ history jstep) (baseLaw rows (depth+1) d) ℓ
      (frozenImpulse F depth (history jstep).1 (history jstep).2)
    let k := canonical P ℓ ξ p
    let f := obs E (raw k b)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
    observed Λ ζ s p hH E=densityLaw (vol d N) f ∧ ContDiff ℝ 2 f ∧ TameRatio f 1 := by
  intro Λ b ℓ P k f
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let β := precisionGain p
  let σ := √(1-β^2)
  let μ := momentumObservedLaw Λ β σ
  have hμM : Measurable (observeMomentum (E:=X) β σ) := by unfold observeMomentum; fun_prop
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hμM.aemeasurable).2 inferInstance
  obtain ⟨hβ,_,hβ₂⟩ := precisionGain_bounds hp
  have hβ₁ : β≤1 := (sq_le_sq₀ hβ.le zero_le_one).mp (by simpa [β] using hβ₂)
  have hη : 0<noise ξ p := (physical_observation_variance hξ hβ.le hβ₁).1
  have hℓ : 0<ℓ := length_pos (history jstep).1 (history jstep).2
  have hTwo := VisitObservedPhaseTwoSided.actual_observed_two_sided F depth hξ history jstep hβ.le hβ₁
  dsimp only at hTwo
  obtain ⟨f₀,hf₀,hC,hP,⟨D,hD,hRat⟩,C,c,B,e,hC₀,hc,hB,he,hUp,hLow,
      hK⟩ :
    ∃ f₀ : Joint X→ℝ, μ.map (WithLp.toLp 2)=densityLaw volume f₀ ∧ ContDiff ℝ 2 f₀ ∧
      (∀y,0<f₀ y) ∧ (∃ D>0,∀y,‖fderiv ℝ f₀ y‖≤D*(1+‖y‖)*f₀ y) ∧
      ∃ C c B e : ℝ,0<C ∧ 0<c ∧ 0<B ∧ 0<e ∧
        (∀y,f₀ y≤C*exp (-c*‖y‖^2)) ∧ (∀y,B*exp (-e*‖y‖^2)≤f₀ y) ∧
        k=(fun y=>f₀ y/stdDensity y) := by
    obtain ⟨hLaw,hC,hP,hD,C,c,B,e,hC₀,hc,hB,he,hUp,hLow⟩ := hTwo
    exact ⟨_,hLaw,hC,hP,hD,C,c,B,e,hC₀,hc,hB,he,hUp,hLow,canonical_eq P hℓ hη⟩
  have hQ : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X :=
    V0808GainNativeHaarOrigin.Iso.actual hg (hH ▸ ζ : Reduction g (h+1)) hs hp
  have hraw := lift_phase μ b hQ f₀ hf₀ hC hP hC₀ hc hB he hD hUp hLow hRat
  rw [←hK] at hraw
  have hObs : observed Λ ζ s p hH E=(observed Λ ζ s p hH (id : State d N→State d N)).map E := by
    change (wide Λ ζ s p).map ((E : _→_) ∘ take hH)=((wide Λ ζ s p).map (take hH)).map E
    exact (Measure.map_map hE.continuous.measurable (measurable_take (grid:=g) (d:=d) hH)).symm
  have hRawEq : observed Λ ζ s p hH (id : State d N→State d N)=
      densityLaw (vol d N) (raw k b) := by
    calc
      _ = (μ.prod (stdGaussian (ArraySpace N d))).map
          (fun z : (X×X)×ArraySpace N d=>(z.1.1,replaceProjection (lift b) z.1.2 z.2)) :=
        V0808GainNativeSplitOrigin.Draw.actual Λ hg ζ hH hs hp
      _ = _ := hraw.1
  rw [hObs,hRawEq]
  let : (vol d N).IsAddHaarMeasure := by unfold vol; infer_instance
  exact tame_density_after_priced_chart (vol d N) E hE hI hPF hPI (raw k b) hraw.2.1 hraw.2.2

end
end ColdStartV13.V0808GainNativeHaarOrigin
#assert_standard_axioms ColdStartV13.V0808GainNativeHaarOrigin.unit
#assert_standard_axioms ColdStartV13.V0808GainNativeHaarOrigin.finite
#print axioms ColdStartV13.V0808GainNativeHaarOrigin.unit
#print axioms ColdStartV13.V0808GainNativeHaarOrigin.finite
