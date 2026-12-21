import ColdStartV13.VisitMeanForcePositiveNativeSpeed
import ColdStartV13.VisitMeanForcePhysicalForceRead
import ColdStartV13.VisitMeanForceAncestralDiscretePrice
import ColdStartV13.VisitMeanForceTableEnergyLift
import ColdStartV13.VisitMeanForceActionEnvelope

/-! Exact original physical leaf, genuine gain pushforward, and its
explicit measurable action budget before static λ coupling. -/
namespace ColdStartV13.VisitMeanForceChosenGainSpec
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitMeanForceSourceWeak (rawLaw)
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientFreshPhysicalCenter (center)
open ColdStartV13.VisitStackPhysicalJetField (smooth_mono)
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitMeanForceCostObservable
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def Q (C : Data d) (i : Root C.p) (l : List (Clock C.p)) : X→X :=
  gradient (smoothedPotential (gibbs (scaledPotential C.U C.a)) (radius C.q i.val l))

def physical (C : Data d) (i : Root C.p) (l : List (Clock C.p)) (ξ : ℝ) (x : X) :
    ArraySpace (Total C.p C.H+1) d → X :=
  VisitMeanForcePhysicalForceRead.force C.frame i l (Q C i l) ξ x

theorem actual (C : Data d) (ζ : Reduction C.p C.H) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (l : List (Clock C.p)) (hl : l.length≤C.H-1) (ξ : ℝ) (hξ : 0≤ξ) (hξ₁ : ξ≤1) :
    ∃ u : C.ClockChoice, ∀ (x : X) {S p : ℝ}, S∈Icc (0:ℝ) (1/16) → 10≤p →
      let β := gain p
      let ρ := fun s=>rawLaw (Λ.condKernel x) β (full β (retained C.p C.H ζ s))
      let Φ := physical C i l ξ x
      ∃ T : ArraySpace (Total C.p C.H+1) d ≃ ArraySpace (Total C.p C.H+1) d,
        Measurable T ∧ Measure.map T (ρ 0)=ρ S ∧
        (∫⁻y,ENNReal.ofReal (‖Φ (T y)-Φ y‖^2) ∂(ρ 0)) ≤
          ENNReal.ofReal S*(∫⁻s in Ioc (0:ℝ) S,VisitMeanForcePaidGainEnvelope.price C u ζ Λ ξ (s,x,p)) := by
  have hA : 90≤C.A := by have := C.hA; omega
  have hH : 0<C.H := by unfold Data.H; have := C.k16; omega
  have hN : l.length≤C.k := by unfold Data.H at hl; omega
  obtain ⟨R,P,H,hP,hR,hWeight,hOut,hTimes,hDisc,hTag,hLeaf,hStack⟩ :=
    VisitMeanForceAncestralDiscretePrice.actual (depth:=C.H-1) hA C.k16 (s:=C.s) rfl C.cut
      C.hk C.hU C.hsc C.hlip C.x₀ C.hmode i.val l hl hN
  obtain ⟨u,j,hAddr⟩ := VisitMeanForceTablePointPrice.terminal_address C i l hl
  have hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let π := gibbs (scaledPotential C.U C.a)
  let : IsProbabilityMeasure π :=
    (v13_normalized_posterior_curvature C.hk C.pars.1 hr.1 hr.2 C.hsc
      (C.hU.differentiable one_ne_zero) C.hlip C.x₀ C.hmode).1
  have hf : ContDiff ℝ 2 (smoothedPotential π (radius C.q i.val l)) :=
    smoothedPotential_contDiff π hr.1
  have hQ : ContDiff ℝ 1 (Q C i l) := (toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp
    (hf.fderiv_right (m:=1) (by norm_num))
  have hP₁ := smooth_mono (by norm_num : (1:WithTop ℕ∞)≤3) P hP
  refine ⟨u,?_⟩
  intro x S p hS hp β ρ Φ
  let μ := Λ.condKernel x
  have hG : VisitMeanForcePositiveCarrier.paddedReadPositive hH i l hl P (Q C i l) ξ x=Φ :=
    VisitMeanForcePhysicalForceRead.actual hH C.frame i l hl P hLeaf (Q C i l) ξ x
  obtain ⟨T,hTm,hT,hE⟩ :=
    VisitMeanForcePositiveCarrier.actual hH C.p1 ζ μ hp hS i l hl P hP₁ (Q C i l) hQ ξ x
  rw [hG] at hE
  refine ⟨T,hTm,hT,hE.trans ?_⟩
  refine mul_le_mul' le_rfl ?_
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' : s∈Icc (0:ℝ) (1/16) := ⟨hs.1.le,hs.2.trans hS.2⟩
  have ht : (0:ℝ)∈Icc 0 (1/2) := by norm_num
  have hpRow := VisitMeanForceTableEnergyLift.actual C ht u ζ μ x hs' hp i l hl j ξ
    (fun y=>‖fderiv ℝ Φ y (velocity μ β (full β (retained C.p C.H ζ s))
      (tangent β (retained C.p C.H ζ s) (bare C.p C.H ζ)) y)‖^2)
    (hAddr 0 x) (fun y=>by
      have hRate := VisitMeanForcePositiveNativeSpeed.actual hH C.p1 ζ μ hp hs'
        C.hk C.pars.1 C.pars.2.1 C.hU C.hsc C.hlip C.x₀ C.hmode hξ hξ₁
        C.frame i l hl R P hP₁ hOut hTimes hR hWeight hTag H hDisc hLeaf hStack x y
      change ‖fderiv ℝ
        (VisitMeanForcePositiveCarrier.paddedReadPositive hH i l hl P (Q C i l) ξ x) y
        (velocity μ β (full β (retained C.p C.H ζ s))
          (tangent β (retained C.p C.H ζ s) (bare C.p C.H ζ)) y)‖^2 ≤ _ at hRate
      rw [hG] at hRate
      exact hRate)
  simpa only [VisitMeanForcePaidGainEnvelope.price,VisitMeanForceSurvivalBudget.scoreAt,
    VisitMeanForceSurvivalBudget.tableAt,clip_eq hs',max_eq_right hp] using hpRow

end
end ColdStartV13.VisitMeanForceChosenGainSpec
#print axioms ColdStartV13.VisitMeanForceChosenGainSpec.actual
