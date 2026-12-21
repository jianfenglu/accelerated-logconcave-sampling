import ColdStartV13.VisitStackAuxiliaryFreshMark

namespace ColdStartV13.VisitStackAuxiliaryFreshENN
open Set MeasureTheory ProbabilityTheory Real ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.GaussianSobolev
open ColdStartV13.VisitGrid ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.GaussianObservationTwo ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientLocalNativeLagThreshold ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.VisitCoefficientActualEightPortWiring ColdStartV13.VisitFreshScoreThreshold
open ColdStartV13.VisitFreshScoreTolerance ColdStartV13.VisitStackAuxiliaryFreshConsumer
open ColdStartV13.VisitStackPaidLagFresh ColdStartV13.VisitStackPaidRiesz
open scoped BigOperators ENNReal
noncomputable section

/-- The same numerical fresh mark bound in the nonnegative integral
needed for original coefficient/restriction Fubini. It includes the
integrability witness, not an integral-only assertion. -/
theorem actual (target : ℕ) :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A→
    ∀(i : Root C.p) (a : Prefix C.p C.H),
      let E := Space d
      let Z := E×E
      let r := radius C.q i.val (List.ofFn a.2)
      let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
      let μ := gibbs (scaledPotential C.U C.a)
      let γ := (stdGaussian E).prod (stdGaussian E)
      ∀(u : Times) (θ : E→Z≃ᵐZ),
        (∀x z,θ x z=z+correction C.frame hr.1 hr.2 u x z) →
        let g₁ := time C.p (C.q^2) u.2.1
        let g₂ := tilt (C.q^2) C.L u.2.2
        ∀x,(∫⁻ z,ENNReal.ofReal (∑j : Option Bool,‖pairPaid r (sourceScore μ r g₁ g₂ θ (x,z)) j‖^2) ∂γ)
          ≤ENNReal.ofReal ((base C)⁻¹^target) := by
  obtain ⟨A0,hNumeric⟩ := VisitStackAuxiliaryFreshMark.actual target
  obtain ⟨A1,hCoupled⟩ := VisitStackAuxiliaryPostfitCoupling.actual (target+10)
  refine ⟨max A0 A1,?_⟩
  intro d C hA i a E Z r hr μ γ u θ hθ g₁ g₂ x
  let t := (base C)^(target+10)
  have ht : 0<t := pow_pos ((by norm_num : (0:ℝ)<2).trans_le (list_budget C i a).1) _
  obtain ⟨A,φ,Ψ,_,hLaw⟩ := hCoupled C ((le_max_right _ _).trans hA) i a
  let T := fun y (z : Z)=> (GainAngleRead.orderedRead A r y (Ψ y u.1 z).1 (Ψ y u.1 z).2 g₁ g₂,
    A g₂ 0 y (Ψ y u.1 z).2)
  obtain ⟨hg,hCoupling⟩ := hLaw u θ t hθ ht.le le_rfl
  obtain ⟨hC,hI,_⟩ := VisitStackAuxiliaryFreshConsumer.from_coupling C i a u T θ t ht.le hθ hg
    (fun y=>(hCoupling y).1) (fun y=>(hCoupling y).2.1) (fun y=>(hCoupling y).2.2.1)
    (fun y=>(hCoupling y).2.2.2) x
  let G := fun z : Z=>sourceScore μ r g₁ g₂ θ (x,z)
  let f := fun z : Z=>∑ j : Option Bool,‖pairPaid r (G z) j‖^2
  have hM (j : Option Bool) : AEStronglyMeasurable (fun z=>‖pairPaid r (G z) j‖^2) γ :=
    (((pairPaid_continuous r j).comp hC).norm.pow 2).aestronglyMeasurable
  have hE : AEStronglyMeasurable f γ :=
    Finset.aestronglyMeasurable_fun_sum _ (fun j _=>hM j)
  have hB : ∀ z,0≤f z := fun z=>Finset.sum_nonneg (fun j _=>sq_nonneg _)
  have hF : Integrable f γ := (hI.const_mul (3*(r⁻¹)^2)).mono' hE
    (Filter.Eventually.of_forall fun z=>by
      rw [Real.norm_of_nonneg (hB z)]
      exact square_sum hr.1 hr.2 (G z))
  change (∫⁻ z,ENNReal.ofReal (f z) ∂γ)≤_
  rw [←ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ hB)]
  exact ENNReal.ofReal_le_ofReal (hNumeric C ((le_max_left _ _).trans hA) i a u θ hθ x)
end
end ColdStartV13.VisitStackAuxiliaryFreshENN
#print axioms ColdStartV13.VisitStackAuxiliaryFreshENN.actual
