import ColdStartV13.VisitActualScheduledMomentumEnergy
import ColdStartV13.VisitNativeF2ActualWindow

namespace ColdStartV13.VisitNativeF2ActualWindow
open MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap InnerProductSpace Filter
open scoped ENNReal ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitActualPhaseMomentumL2 (continuous_score)
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "S" => State d m
local notation "Γ" => stdGaussian X

/-- Integrate an a.e. pointwise tested bill on the original *same*
observed law. The quantitative momentum moment is proved from the
true phase entropy difference, never assumed side-by-side. -/
theorem integrate_actual_bound {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s)
    (hCut : B^2≤K) (b : Fin m→ℝ)
    (hQ : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod Γ)≠⊤) (μ : Measure S) {p : ℝ} (hp : 10≤p)
    (hp' : p≤100*(Precision.bits B K s:ℝ)+16)
    (C : S≃S) (hC : Continuous C) (hI : Continuous C.symm)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (hKlaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k)
    (hμ : μ=densityLaw ((Γ).prod (stdGaussian (ArraySpace m d)))
      (fun y=>k (WithLp.toLp 2 (rawRead b y))))
    (G : S→ℝ) {M : ℝ} (hM : 0≤M)
    (hG : ∀ᵐ y ∂μ.map C,G y≤M*‖observedMark k p b C y‖^2) :
    (∫⁻ y,ENNReal.ofReal (G y) ∂μ.map C)≤
      ENNReal.ofReal (M*(Precision.q B K)⁻¹^12)*
        ENNReal.ofReal ((klDiv Λ (ν.prod Γ)).toReal-(klDiv Λ.fst ν).toReal) := by
  let z := observedMark k p b C
  let K₀ := (klDiv Λ (ν.prod Γ)).toReal-(klDiv Λ.fst ν).toReal
  have hRead : Continuous (rawRead (d:=d) b) :=
    continuous_fst.prodMk ((lift b).adjoint.continuous.comp continuous_snd)
  have hZ' : Continuous z :=
    (toDual ℝ X).symm.continuous.comp
      ((continuous_score k hk hkP p).comp (hRead.comp hI))
  have hZ : Measurable (fun y : S=>ENNReal.ofReal (‖z y‖^2)) :=
    (hZ'.norm.pow 2).measurable.ennreal_ofReal
  have hInt : (∫⁻ y,ENNReal.ofReal (‖z y‖^2) ∂μ.map C)≤
      ENNReal.ofReal (3*p)*ENNReal.ofReal K₀ :=
    native_energy b hQ Λ ν hKL μ hp C hC hI k hk hkP hKlaw hμ
  refine (show _≤∫⁻ y : S,ENNReal.ofReal M*ENNReal.ofReal (‖z y‖^2) ∂μ.map C
    from lintegral_mono_ae ?_).trans ?_
  · filter_upwards [hG] with y hy
    rw [←ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal hy
  rw [lintegral_const_mul _ hZ]
  calc
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal (3*p)*ENNReal.ofReal K₀) :=
      by gcongr
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal ((Precision.q B K)⁻¹^12)*ENNReal.ofReal K₀) :=
      by
        have hprec : ENNReal.ofReal (3*p)≤ENNReal.ofReal ((Precision.q B K)⁻¹^12) :=
          ENNReal.ofReal_le_ofReal (precision_upper hB hK hdy hCut hp')
        gcongr
    _ = _ := by rw [←mul_assoc,←ENNReal.ofReal_mul hM]

#print axioms integrate_actual_bound
end
end ColdStartV13.VisitNativeF2ActualWindow
