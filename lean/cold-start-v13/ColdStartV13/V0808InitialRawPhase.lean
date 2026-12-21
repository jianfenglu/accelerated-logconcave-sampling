import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitGaussianArrayLikelihood
import ColdStartV13.VisitJointPhaseDensityPullback
import ColdStartV13.VisitNativeAncestralDensity
import ColdStartV13.VisitActualMixedArrayDensity
import ColdStartV13.VisitActualUniformGainLikelihood

/-! The original same-likelihood phase read, isolated from the
terminal B_p Fisher, root-chart, and clock-FTC import graphs. The proof
of raw_phase below is the exact checked body from
VisitTerminalRoughBPFisher.raw_phase in 0624dece. No chart or likelihood
is newly selected. -/
namespace ColdStartV13.V0808InitialRawPhase
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitActualMixedArrayDensity (actual_mixed_observed_isometry)
open ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitGaussianArrayLikelihood (gaussian_read_kernel gaussian_pair_to_L2)
open ColdStartV13.VisitJointPhaseDensityPullback (map_density_pullback)
open ColdStartV13.VisitActualMovingGainLikelihood (native_likelihood_from_retained)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_contDiff stdDensity_pos stdGaussian_eq_densityLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitController
open scoped ENNReal ContDiff ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1050000
variable {d grid rows m : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => X×X
local notation "Γ" => stdGaussian X

/-! These three transport identities and two raw-read definitions
are copied from the existing checked PhaseMomentumL2/NativeMomentumEnergy
proofs. Isolating them avoids their downstream conditional L² imports. -/
theorem actual_observed_relative_density (Λ : Measure S) (β : ℝ)
    (k : Joint X→ℝ) (hk : Measurable k)
    (hLaw : (momentumObservedLaw Λ β (√(1-β^2))).map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    momentumObservedLaw Λ β (√(1-β^2))=
      densityLaw ((Γ).prod Γ) (k ∘ WithLp.toLp 2) := by
  let T : S→Joint X := WithLp.toLp 2
  let U : Joint X→S := WithLp.ofLp
  let μ := momentumObservedLaw Λ β (√(1-β^2))
  have hT : Measurable T := WithLp.measurable_toLp 2 _
  have hU : Measurable U := WithLp.measurable_ofLp 2 _
  have hMap : (densityLaw ((Γ).prod Γ) (k ∘ T)).map T=densityLaw (stdGaussian (Joint X)) k := by
    let g : Joint X→ℝ≥0∞ := fun x=>ENNReal.ofReal (k x)
    have hg : Measurable g := hk.ennreal_ofReal
    have hPull := map_density_pullback ((Γ).prod Γ) hT hg
    rw [show ((Γ).prod Γ).map T=stdGaussian (Joint X) from gaussian_pair_to_L2] at hPull
    exact hPull
  have he := congrArg (fun m : Measure (Joint X)=>m.map U) (hLaw.trans hMap.symm)
  rw [Measure.map_map hU hT,Measure.map_map hU hT,show U ∘ T=id from rfl,Measure.map_id,Measure.map_id] at he
  exact he

def rawRead (b : Fin m→ℝ) (y : State d m) : S := (y.1,(lift b).adjoint y.2)

theorem rawRead_meas (b : Fin m→ℝ) : Measurable (rawRead (d:=d) b) :=
  measurable_fst.prodMk ((lift b).adjoint.continuous.measurable.comp measurable_snd)

theorem rawRead_standard (b : Fin m→ℝ)
    (hQ : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X) :
    ((stdGaussian X).prod (stdGaussian (ArraySpace m d))).map (rawRead b)=(Γ).prod Γ := by
  let E := ArraySpace m d
  let Q := lift (d:=d) b
  have hM : Measurable (readComp Q hQ) :=
    Q.adjoint.continuous.measurable.prodMk (remComp Q hQ).continuous.measurable
  have h := congrArg (Measure.map (Prod.fst : X×Complement Q→X)) (gaussian_read_kernel Q hQ)
  rw [Measure.map_map measurable_fst hM,Measure.map_fst_prod,measure_univ,one_smul] at h
  change (stdGaussian E).map Q.adjoint=Γ at h
  have hPair := Measure.map_prod_map Γ (stdGaussian E) (measurable_id : Measurable (id : X→X))
    Q.adjoint.continuous.measurable
  rw [Measure.map_id,h] at hPair
  exact hPair.symm

/-- The literal original raw read selects the same actual momentum
phase. Both densities are tied to the same k; no choice of projection
direction is made after the law is fixed. -/
theorem mapped_raw (b : Fin m→ℝ)
    (hQ : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X)
    (Λ : Measure S) (μ : Measure (State d m)) (β : ℝ) (k : Joint X→ℝ) (hk : Measurable k)
    (hK : (momentumObservedLaw Λ β (√(1-β^2))).map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k)
    (hμ : μ=densityLaw ((Γ).prod (stdGaussian (ArraySpace m d))) (fun y=>k (WithLp.toLp 2 (rawRead b y)))) :
    μ.map (rawRead b)=momentumObservedLaw Λ β (√(1-β^2)) := by
  rw [hμ,actual_observed_relative_density Λ β k hk hK]
  let g : S→ℝ≥0∞ := fun z=>ENNReal.ofReal (k (WithLp.toLp 2 z))
  have hg : Measurable g := (hk.comp (WithLp.measurable_toLp 2 _)).ennreal_ofReal
  have hPull := map_density_pullback ((Γ).prod (stdGaussian (ArraySpace m d))) (rawRead_meas b) hg
  rw [rawRead_standard b hQ] at hPull
  exact hPull


theorem rawRead_literal (b : Fin m→ℝ) (y : State d m) :
    rawRead b y=(y.1,(lift b).adjoint y.2) := rfl

theorem raw_phase (F:Frame rows q L X)(depth:ℕ)(ξ:ℝ)(hist:ℕ→ℝ×ℝ)(step H nw time:ℕ)
    (hg:1≤grid)(g₁ g₂:ℝ)(paths:Fin nw→List (Edge grid))(hpaths:Function.Injective paths)
    (ζ:Fin (paddedRows grid H nw g₁ g₂).length→ℝ)(hζ₀:∀i,0≤ζ i)(hζ₁:∀i,ζ i≤1)
    {p:ℝ}(hp:10≤p)(k:Joint X→ℝ)(hk:ContDiff ℝ 2 k) :
    let Λ:=phaseLaw F depth ξ hist (step+1)
    let β:=precisionGain p
    let ν:=momentumObservedLaw Λ β (sqrt (1-β^2))
    let n:=(paddedRows grid H nw g₁ g₂).length
    let η:=reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let b:=observedColumn (spareCompletion η) (Fin.last n) β
    ν.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    (rawLaw F depth ξ hist step H nw time g₁ g₂ paths ζ p).map (rawRead b)=ν := by
  intro Λ β ν n η b hK
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ hist (step+1)).1
  let f:=fun z:Joint X=>stdDensity z*k z
  have hf:Measurable f:=stdDensity_contDiff.continuous.measurable.mul hk.continuous.measurable
  have hLawF : densityLaw (stdGaussian (Joint X)) k=densityLaw volume f := by
    rw [stdGaussian_eq_densityLaw]
    unfold densityLaw
    rw [←withDensity_mul _ stdDensity_contDiff.continuous.measurable.ennreal_ofReal
      hk.continuous.measurable.ennreal_ofReal]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (stdDensity_pos z).le).symm
  have hn := native_likelihood_from_retained Λ H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁
    hp f hf (hK.trans hLawF)
  have hRaw : rawLaw F depth ξ hist step H nw time g₁ g₂ paths ζ p =
      densityLaw ((stdGaussian X).prod (stdGaussian (ArraySpace (n+1) d)))
        (fun z=>k (WithLp.toLp 2 (rawRead b z))) := by
    refine hn.trans ?_
    congr 1
    funext z
    let w:=WithLp.toLp 2 (rawRead b z)
    change (stdDensity w*k w)/stdDensity w=k w
    field_simp [(stdDensity_pos w).ne']
  exact mapped_raw b
    (actual_mixed_observed_isometry (d:=d) H nw hg g₁ g₂ ζ hζ₀ hζ₁ hp)
    Λ _ β k hk.continuous.measurable hK hRaw

/-- Transport the exact original native read through the supplied
selected chart and its inverse. In the initial-lane specialization
the law and column below are definitionally the baseline
VisitEdropInitialClockDerivative.source and .column; neither the
clock theorem nor original chart construction is imported here. -/
theorem on_chart (F:Frame rows q L X)(depth:ℕ)(ξ:ℝ)(hist:ℕ→ℝ×ℝ)(step H nw time:ℕ)
    (hg:1≤grid)(g₁ g₂:ℝ)(paths:Fin nw→List (Edge grid))(hpaths:Function.Injective paths)
    (ζ:Fin (paddedRows grid H nw g₁ g₂).length→ℝ)(hζ₀:∀i,0≤ζ i)(hζ₁:∀i,ζ i≤1)
    {p:ℝ}(hp:10≤p)(k:Joint X→ℝ)(hk:ContDiff ℝ 2 k) :
    let Λ:=phaseLaw F depth ξ hist (step+1)
    let β:=precisionGain p
    let ν:=momentumObservedLaw Λ β (sqrt (1-β^2))
    let n:=(paddedRows grid H nw g₁ g₂).length
    let η:=reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let b:=observedColumn (spareCompletion η) (Fin.last n) β
    ν.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    ∀ (E : State d (n+1)≃State d (n+1)),Continuous E → Continuous E.symm →
    ((rawLaw F depth ξ hist step H nw time g₁ g₂ paths ζ p).map E).map (rawRead b ∘ E.symm)=ν := by
  intro Λ β ν n η b hK E hE hI
  let R := rawRead (d:=d) b
  have hR : Measurable R := rawRead_meas _
  rw [Measure.map_map (hR.comp hI.measurable) hE.measurable]
  have hcomp : (R ∘ E.symm) ∘ E=R := funext (fun y=>congrArg R (E.symm_apply_apply y))
  rw [hcomp]
  exact raw_phase F depth ξ hist step H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp k hk hK

end
end ColdStartV13.V0808InitialRawPhase

#assert_standard_axioms ColdStartV13.V0808InitialRawPhase.actual_observed_relative_density
#assert_standard_axioms ColdStartV13.V0808InitialRawPhase.mapped_raw
#assert_standard_axioms ColdStartV13.V0808InitialRawPhase.raw_phase
#assert_standard_axioms ColdStartV13.V0808InitialRawPhase.on_chart
#print axioms ColdStartV13.V0808InitialRawPhase.raw_phase
#print axioms ColdStartV13.V0808InitialRawPhase.on_chart
