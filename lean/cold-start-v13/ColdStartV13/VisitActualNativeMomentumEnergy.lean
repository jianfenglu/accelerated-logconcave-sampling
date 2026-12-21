import ColdStartV13.VisitActualPhaseMomentumL2
import ColdStartV13.VisitActualMovingGainLikelihood
import ColdStartV13.VisitNativeAncestralDensity
import ColdStartV13.VisitComplementCoordinates

namespace ColdStartV13.VisitActualNativeMomentumEnergy
open Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitGaussianArrayLikelihood ColdStartV13.VisitJointPhaseDensityPullback
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitActualPhaseMomentumL2
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitActualMixedArrayDensity
open ColdStartV13.VisitActualMovingGainLikelihood ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSparePhysical ColdStartV13.ComparisonTableTree ColdStartV13.VisitController
open ColdStartV13.VisitActualPositionSourceLaw
open scoped ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1000000
variable {d m : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "Γ" => stdGaussian X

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

/-- Z k b C / β on the genuine observed state. The Riesz map only
turns the original normalized score covector into its actual vector. -/
def observedMark (k : Joint X→ℝ) (p : ℝ) (b : Fin m→ℝ)
    (C : State d m≃State d m) (y : State d m) : X :=
  (toDual ℝ X).symm (score k p (rawRead b (C.symm y)))

theorem native_energy (b : Fin m→ℝ)
    (hQ : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X)
    (Λ : Measure S) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod Γ)≠⊤) (μ : Measure (State d m)) {p : ℝ} (hp : 10≤p)
    (C : State d m≃State d m) (hC : Continuous C) (hI : Continuous C.symm)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (hK : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k)
    (hμ : μ=densityLaw ((Γ).prod (stdGaussian (ArraySpace m d))) (fun y=>k (WithLp.toLp 2 (rawRead b y)))) :
    let K := (klDiv Λ (ν.prod Γ)).toReal-(klDiv Λ.fst ν).toReal
    (∫⁻ y,ENNReal.ofReal (‖observedMark k p b C y‖^2) ∂μ.map C)≤
      ENNReal.ofReal (3*p)*ENNReal.ofReal K := by
  intro K
  let R := rawRead b ∘ C.symm
  let Z := fun z : S=>ENNReal.ofReal (‖score k p z‖^2)
  have hZ : Measurable Z := ((continuous_score k hk hkP p).norm.pow 2).measurable.ennreal_ofReal
  have hR : Measurable R := (rawRead_meas b).comp hI.measurable
  have hpush : (μ.map C).map R = momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2)) := by
    rw [Measure.map_map hR hC.measurable]
    have he : R ∘ C=rawRead b := by
      funext y
      exact congrArg (rawRead b) (C.symm_apply_apply y)
    rw [he]
    exact mapped_raw b hQ Λ μ _ k hk.continuous.measurable hK hμ
  have hEq (y : State d m) : ‖observedMark k p b C y‖=‖score k p (R y)‖ :=
    (toDual ℝ X).symm.norm_map _
  simp_rw [hEq]
  change (∫⁻ y,Z (R y) ∂μ.map C)≤_
  rw [←lintegral_map hZ hR,hpush]
  exact phase_energy Λ ν hKL hp k hk hkP hK

#print axioms mapped_raw
#print axioms native_energy
end
end ColdStartV13.VisitActualNativeMomentumEnergy
