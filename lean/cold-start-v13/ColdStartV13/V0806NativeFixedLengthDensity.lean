import ColdStartV13.VisitStackAuxiliaryFixedLengthRawDraw
import ColdStartV13.VisitStackAuxiliaryFixedLengthIsometry
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitRawFullDensity
import ColdStartV13.VisitGaussianArrayLikelihood
import ColdStartV13.VisitFullArrayChart

namespace ColdStartV13.V0806NativeFixedLengthDensity
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthRawDraw (fill measurable_fill)
open ColdStartV13.VisitFullArrayChart (coordinates coordinates_apply)
open ColdStartV13.VisitComplementCoordinates (Complement remComp remComp_apply_coe remComp_stdGaussian)
open ColdStartV13.VisitRankOneGaussian (replaceProjection remainder read_replacement replaceProjection_split)
open ColdStartV13.VisitGaussianArrayLikelihood (raw_gaussian_likelihood)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity (obs)
open scoped ENNReal ContDiff
noncomputable section
variable {d grid H h : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M grid h) d
local notation "S" => State d (M grid h)

theorem raw_density (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hg : 1≤grid)
    (ζ : Reduction grid H) (hH : H=h+1) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (k : Joint X→ℝ) (hk : Measurable k)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let b := column (hH ▸ ζ : Reduction grid (h+1)) s p
    observed Λ ζ s p hH (id : S→S)=
      densityLaw ((stdGaussian X).prod (stdGaussian A)) (fun v=>k (WithLp.toLp 2 (v.1,(lift (d:=d) b).adjoint v.2))) := by
  intro b
  let Q := lift (d:=d) b
  let ζ' : Reduction grid (h+1) := hH ▸ ζ
  have hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X :=
    VisitStackAuxiliaryFixedLengthIsometry.actual (d:=d) (grid:=grid) (h:=h) hg ζ' hs hp
  let Γ := observed Λ ζ s p hH (id : S→S)
  let β := precisionGain p
  let μ := momentumObservedLaw Λ β (√(1-β^2))
  have hObs : Measurable (observeMomentum (E:=X) β (√(1-β^2))) := by
    unfold observeMomentum
    fun_prop
  let : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure ((Λ.prod (stdGaussian X)).map (observeMomentum β (√(1-β^2))))
    exact (Measure.isProbabilityMeasure_map_iff hObs.aemeasurable).mpr inferInstance
  let R := coordinates Q hQ
  let T := Prod.map (WithLp.toLp 2 : X×X→Joint X) (remComp Q hQ)
  have hEq : R ∘ fill Q=T := by
    funext z
    have hρ := read_replacement Q hQ z.1.2 z.2
    change coordinates Q hQ (z.1.1,replaceProjection Q z.1.2 z.2)=
      (WithLp.toLp 2 z.1,remComp Q hQ z.2)
    rw [coordinates_apply,hρ]
    congr 1
    apply Subtype.ext
    simp only [remComp_apply_coe]
    change replaceProjection Q z.1.2 z.2-Q (Q.adjoint (replaceProjection Q z.1.2 z.2))=remainder Q z.2
    rw [hρ,replaceProjection_split,add_sub_cancel_right]
  have hMap : Γ.map R=(densityLaw (stdGaussian (Joint X)) k).prod (stdGaussian (Complement Q)) := by
    rw [show Γ=(μ.prod (stdGaussian A)).map (fill Q) from
      VisitStackAuxiliaryFixedLengthRawDraw.actual Λ hg ζ hH hs hp,
      Measure.map_map R.continuous.measurable (measurable_fill Q),hEq]
    unfold T
    rw [←Measure.map_prod_map _ _ (WithLp.measurable_toLp 2 _) (remComp Q hQ).continuous.measurable,
      remComp_stdGaussian,hLaw]
  let f := fun y : Joint X=>stdDensity y*k y
  have hf : Measurable f := stdDensity_contDiff.continuous.measurable.mul hk
  have hD : densityLaw (stdGaussian (Joint X)) k=densityLaw volume f := by
    rw [stdGaussian_eq_densityLaw]
    unfold densityLaw
    rw [←withDensity_mul _ stdDensity_contDiff.continuous.measurable.ennreal_ofReal hk.ennreal_ofReal]
    congr 1
    funext y
    exact (ENNReal.ofReal_mul (stdDensity_pos y).le).symm
  rw [hD] at hMap
  refine (raw_gaussian_likelihood Q hQ Γ f hf hMap).trans ?_
  congr 1
  funext y
  let v := WithLp.toLp 2 (y.1,(lift (d:=d) b).adjoint y.2)
  change (stdDensity v*k v)/stdDensity v=k v
  field_simp [(stdDensity_pos v).ne']

/-- Literal same finite-p Haar density of the observed deterministic
length after the selected physical chart. -/
theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hg : 1≤grid)
    (ζ : Reduction grid H) (hH : H=h+1) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k)
    (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm) :
    let b := column (hH ▸ ζ : Reduction grid (h+1)) s p
    observed Λ ζ s p hH E=densityLaw (vol d (M grid h)) (obs E (raw k b)) ∧
      ContDiff ℝ 2 (obs E (raw k b)) ∧ (∀v,0<obs E (raw k b) v) := by
  intro b
  let Γ := observed Λ ζ s p hH (id : S→S)
  have hPush : Γ.map E=observed Λ ζ s p hH E := by
    let T : X×ArraySpace (ColdStartV13.ClockScheduledRetainedColumn.Total grid H+1) d→S :=
      take (grid:=grid) (d:=d) hH
    have hT : Measurable T := measurable_take (grid:=grid) (d:=d) hH
    change ((wide Λ ζ s p).map T).map (⇑E)=(wide Λ ζ s p).map ((⇑E : S→S) ∘ T)
    exact Measure.map_map hE.continuous.measurable hT
  rw [←hPush]
  let W := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  let R := (ContinuousLinearMap.fst ℝ X A).prod
    ((lift (d:=d) b).adjoint.comp (ContinuousLinearMap.snd ℝ X A))
  let f := fun x : S=>k (WithLp.toLp 2 (x.1,(lift (d:=d) b).adjoint x.2))
  have hf : ContDiff ℝ 2 f := (hk.comp W.contDiff).comp R.contDiff
  have hΓ : Γ=densityLaw (vol d (M grid h)) (raw k b) :=
    (raw_density Λ hg ζ hH hs hp k hk.continuous.measurable hLaw).trans
      (VisitRawFullDensity.fixed_ambient_density f hf (fun x=>hkP _)).1
  let m := vol d (M grid h)
  let : m.IsAddHaarMeasure := by dsimp [m,vol]; infer_instance
  rw [hΓ]
  have hF := VisitAmbientGainPDE.raw_jets k hk hkP b
  exact VisitFullArrayChart.positive_C2_density_of_chart m E hE hI _ hF.1 hF.2

end
end ColdStartV13.V0806NativeFixedLengthDensity
#assert_standard_axioms ColdStartV13.V0806NativeFixedLengthDensity.actual
#print axioms ColdStartV13.V0806NativeFixedLengthDensity.actual
