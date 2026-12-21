import ColdStartV13.VisitTerminalUnitTaggedDensity
import ColdStartV13.VisitAmbientGainPDE
import ColdStartV13.VisitCoefficientReadJets
import ColdStartV13.VisitGainScoreEnvelope
import ColdStartV13.VisitActualRawGaussianBounds
import ColdStartV13.VisitObservedPhaseTwoSided
import ColdStartV13.VisitFiniteGaussianProjection

namespace ColdStartV13.V0903UnitTimeLaw

open MeasureTheory ProbabilityTheory WithLp Filter Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitTerminalUnitSource ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitMovingGainScore ColdStartV13.VisitAmbientGainPDE
open ColdStartV13.VisitChartDivergence ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitController ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableTree ColdStartV13.RelativeDeBruijn
open scoped Topology
noncomputable section

/-- Actual active gain at unit attenuation varies along this physical curve. The
input law is the original unit phase, independently completed with a white bank.
The *same* positive likelihood k works for every normalized coefficient,
including at and on both sides of the evaluation time. Thus its continuity
equation is for the physical law, not for an unrelated density with a proposed
velocity. No singular p→∞ limit is used. -/
theorem phase {rows d n : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ)
    {ξ : ℝ} (hξ : 0<ξ) (hist : ℕ→ℝ×ℝ) (step : ℕ)
    (C : State d n≃State d n) (hC : ContDiff ℝ 2 C) (hi : ContDiff ℝ 2 C.symm) :
    let μ := phaseLaw F depth ξ hist (step+1)
    let γ := stdGaussian (ArraySpace n d)
    let lifted := fun (c : Fin n→ℝ)=>(μ.prod γ).map (fun z=>(z.1.1,
      replaceProjection (lift c) z.1.2 z.2))
    ∃ k : Joint (Space d)→ℝ, ContDiff ℝ 2 k ∧ (∀x,0<k x) ∧
      (∃K>0,∀x,‖fderiv ℝ (Real.log ∘ k) x‖≤K*(1+‖x‖)) ∧
      (∀ c : Fin n→ℝ, (∑j,(c j)^2)=1 →
        lifted c=densityLaw (vol d n) (raw k c) ∧ VisitFiniteGaussianProjection.TameRatio (raw k c) 1) ∧
      ∀(c : ℝ→Fin n→ℝ)(v : Fin n→ℝ)(s : ℝ),
        (∀ i,HasDerivAt (fun t=>c t i) (v i) s) →
        (∀ᶠ t in 𝓝 s, (∑i,(c t i)^2)=1) →
        ∀ y,
          let u := push C (full k (c s) v)
          let f := fun t=>obs C (raw k (c t))
          HasDerivAt (fun t=>Real.log (f t y))
            (-div u y-fderiv ℝ (Real.log ∘ f s) y (u y)) s := by
  intro μ γ lifted
  let : IsProbabilityMeasure μ := (phaseLaw_hasMoment F depth ξ hist (step+1)).1
  have hTwo := VisitObservedPhaseTwoSided.actual_observed_two_sided F depth hξ hist step (β:=1) zero_le_one le_rfl
  have idL : VisitObservedPhaseWhite.momentumObservedLaw μ 1 (Real.sqrt (1-(1:ℝ)^2))=μ := by
    rw [show Real.sqrt (1-(1:ℝ)^2)=0 by norm_num, VisitObservedPhaseWhite.momentumObservedLaw]
    have e : VisitObservedPhaseWhite.observeMomentum (E:=Space d) 1 0=Prod.fst := by
      funext z; simp [VisitObservedPhaseWhite.observeMomentum]
    rw [e,measurePreserving_fst.map_eq]
  dsimp only at hTwo
  change VisitObservedPhaseWhite.momentumObservedLaw (phaseLaw F depth ξ hist (step+1)) 1 (Real.sqrt (1-(1:ℝ)^2))=μ at idL
  rw [idL] at hTwo
  obtain ⟨f,hf,hC2,hp,⟨J,hJ,hj⟩,U,a,L,b,hU,ha,hL,hb,up,lo⟩ :
      ∃ f : Joint (Space d)→ℝ, μ.map (WithLp.toLp 2)=densityLaw volume f ∧ ContDiff ℝ 2 f ∧
        (∀x,0<f x) ∧ (∃J>0,∀x,‖fderiv ℝ f x‖≤J*(1+‖x‖)*f x) ∧
        ∃U a L b : ℝ,0<U ∧ 0<a ∧ 0<L ∧ 0<b ∧ (∀x,f x≤U*Real.exp (-a*‖x‖^2)) ∧
          (∀x,L*Real.exp (-b*‖x‖^2)≤f x) := ⟨_,hTwo⟩
  let k := fun x : Joint (Space d)=>f x/stdDensity x
  have hk : ContDiff ℝ 2 k := hC2.div stdDensity_contDiff (fun z=>(stdDensity_pos z).ne')
  have hpos (x) : 0<k x := div_pos (hp x) (stdDensity_pos _)
  refine ⟨k,hk,hpos,⟨J+1,by linarith,VisitGainScoreEnvelope.retained_relative_score_bound f hC2 hp J hj⟩,?_,?_⟩
  · intro c hc
    let T := readL (d:=d) c
    have hQ := lift_isometry (d:=d) c hc
    have hW : HasLaw (id : ArraySpace n d→ArraySpace n d) γ γ :=
      ⟨measurable_id.aemeasurable,Measure.map_id⟩
    have h := unit_law μ γ id measurable_id hW (lift c) hQ f hC2 hf
    constructor
    · exact h.trans (VisitRawFullDensity.fixed_ambient_density (k ∘ T) (hk.comp T.contDiff)
        (fun x=>hpos (T x))).1
    · obtain ⟨U',a',L',b',hU',ha',hL',hb',up',lo'⟩ :=
        VisitAmbientGaussianBounds.ambient_two_sided (lift c) hQ f hU ha hL hb up lo
      obtain ⟨W,hW,grad⟩ := VisitActualRawGaussianBounds.ambient_gradient_ratio (lift c) hQ f hC2 hp hJ.le hj
      refine ⟨(VisitAmbientGainPDE.raw_jets k hk hpos c).1.of_le (by norm_num),U',L',a',b',W,
        hU',hL',ha',hb',hW.le,up',lo',?_⟩
      have eqRaw:raw k c=(fun z:State d n=>pairDensity stdDensity z *
        (f (WithLp.toLp 2 (z.1,(lift c).adjoint z.2))/stdDensity (WithLp.toLp 2 (z.1,(lift c).adjoint z.2)))):=by
        funext z;rfl
      rw [eqRaw]
      simpa only [pow_one] using grad
  · intro c v s hv hnorm y
    have hh : ∀ᶠ t in 𝓝 s, (∑i,(c t i)^2)=(1:ℝ)^2 := by simpa using hnorm
    exact observed_gain_strong k hk hpos c v s hv
      (VisitCoefficientReadJets.m_perp_dot v hv hh) C hC hi y

/-- Exact joint-law transport for the original physicalBase/physicalVisit
labels. The coefficient may be varied independently of the sampling
representation: the entire old phase, not merely its momentum marginal,
is retained on both sides. -/
theorem tagged {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d))
    (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ) (step H nw time : ℕ) (g₁ g₂:ℝ)
    (paths : Fin nw→List (Edge grid)) (hi : Function.Injective paths)
    (ζ : Fin (VisitReducedInitialRow.paddedRows grid H nw g₁ g₂).length→ℝ) :
    let η := VisitReducedArrayGainGeometry.reduced (VisitReducedInitialRow.paddedCoeff grid H nw g₁ g₂) ζ
    let e := VisitSubarrayCoordinates.spareCompletion η
    let Q := lift (d:=d) e
    let n := (VisitReducedInitialRow.paddedRows grid H nw g₁ g₂).length+1
    let P := phaseLaw F depth ξ hist (step+1)
    VisitTerminalUnitTaggedDensity.inputLaw F depth ξ hist step H nw time g₁ g₂ paths ζ =
      (P.prod (stdGaussian (ArraySpace n d))).map (fun z=>(z.1.1,replaceProjection Q z.1.2 z.2)) := by
  intro η e Q n P
  let : IsProbabilityMeasure P := (phaseLaw_hasMoment F depth ξ hist (step+1)).1
  let tags := VisitActualMixedGainTape.actualMixedTags H time g₁ g₂ paths
  let G := VisitActualMixedGainTape.taggedArray (d:=d) tags
  let γ := stdGaussian (ArraySpace n d)
  have mG : Measurable G := VisitActualMixedGainTape.taggedArray_measurable _
  have hG : (VisitGaussianSupply.baseMeasure d).map G=γ :=
    (VisitActualMixedGainTape.taggedArray_standard tags
      (VisitActualMixedGainTape.actualMixedTags_injective H time g₁ g₂ paths hi)).map_eq
  let Z := fun z : (Space d×Space d)×ArraySpace n d=>(z.1.1,replaceProjection Q z.1.2 z.2)
  have mZ : Measurable Z := by dsimp [Z,replaceProjection];fun_prop
  have eq : P.prod γ=(P.prod (VisitGaussianSupply.baseMeasure d)).map (Prod.map id G) := by
    rw [←hG]; simpa only [Measure.map_id] using Measure.map_prod_map P (VisitGaussianSupply.baseMeasure d)
      (measurable_id : Measurable (id : Space d×Space d→Space d×Space d)) mG
  rw [eq,Measure.map_map mZ (measurable_id.prodMap mG)]
  rfl

end
end ColdStartV13.V0903UnitTimeLaw
#print axioms ColdStartV13.V0903UnitTimeLaw.phase
