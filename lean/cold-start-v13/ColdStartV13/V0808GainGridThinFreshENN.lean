import ColdStartV13.VisitStackAuxiliaryPostfitCoupling
import ColdStartV13.VisitStackAuxiliaryFreshConsumer
import ColdStartV13.VisitStackPaidLagFresh

namespace ColdStartV13.V0808GainGridThinFreshENN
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

private theorem τ_ge {d : ℕ} (C : Data d) {r : ℝ} (hr : 0<r) (t : ℝ) : t≤τ C r t := by
  have hPrice (k : ℕ) : 0≤VisitFreshMomentPrices.price d k := by
    have h : 0≤VisitFreshMomentPrices.moment k :=
      integral_nonneg (fun z : ℝ=>pow_nonneg (abs_nonneg z) _)
    unfold VisitFreshMomentPrices.price
    positivity
  let k := (Module.finrank ℝ (Space d):ℝ)
  let b := 14680064*C.q⁻¹^9*C.a
  let c₂ := 18*b*r⁻¹
  let c₃ := 162*b*(r⁻¹)^2
  let P := 2*VisitFreshMomentPrices.price d 2
  let Q := 2*VisitFreshMomentPrices.price d 14
  let G := 38*(1+(P+4))+4*k*c₂
  let H := (16*c₂)*(1+(P+4))+(36+2*k*(2*c₃+4*c₂^2))
  let K := Real.sqrt (Real.exp 2)
  have hP : 0≤P := by dsimp [P]; positivity [hPrice 2]
  have hQ : 0≤Q := by dsimp [Q]; positivity [hPrice 14]
  have hk : 0≤k := Nat.cast_nonneg _
  have hc₂ : 0≤c₂ := by dsimp [c₂,b];positivity [C.frame.q_pos,C.pars.1,hr]
  have hG : 0≤G := by dsimp [G];positivity
  have h₁ : 0≤G*(16+12*P) := by positivity
  have h₂ : 0≤4*H^2*P := by positivity
  have h₃ : 0≤192*(3*k)^2*(1+K) := by dsimp [K];positivity
  change t≤4+t+P+Q+G+G*(16+12*P)+4*H^2*P+192*(3*k)^2*(1+K)
  linarith

/-- One actual same-observation coupled fit supplies both integrability
and the rate. No separate `FreshMark` proof or second coupling choice.
The same numerical fresh mark bound in the nonnegative integral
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
  let B := target+10
  obtain ⟨Amin,hCoupled⟩ := VisitStackAuxiliaryPostfitCoupling.actual B
  refine ⟨Amin,?_⟩
  intro d C hA i a E Z r hr μ γ u θ hθ g₁ g₂ x
  let t := (base C)^B
  have hb : 2≤base C := (list_budget C i a).1
  have hb₀ : 0<base C := (by norm_num : (0:ℝ)<2).trans_le hb
  have ht : 0<t := pow_pos hb₀ _
  obtain ⟨A,φ,Ψ,_,hLaw⟩ := hCoupled C hA i a
  let T := fun y (z : Z)=> (GainAngleRead.orderedRead A r y (Ψ y u.1 z).1 (Ψ y u.1 z).2 g₁ g₂,
    A g₂ 0 y (Ψ y u.1 z).2)
  obtain ⟨hg,hCoupling⟩ := hLaw u θ t hθ ht.le le_rfl
  obtain ⟨hC,hI,hR⟩ := VisitStackAuxiliaryFreshConsumer.from_coupling C i a u T θ t ht.le hθ hg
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
  apply ENNReal.ofReal_le_ofReal
  exact (integrated γ hr.1 hr.2 G hI hM hR).trans (by
    have hi : (τ C r t)⁻¹≤t⁻¹ := (inv_le_inv₀ (ht.trans_le (τ_ge C hr.1 t)) ht).2 (τ_ge C hr.1 t)
    have hr₀ : r⁻¹≤(base C)^4 := (list_budget C i a).2.2.2.2.1
    have h₁ : 3*(r⁻¹)^2≤(base C)^10 := by
      rw [show (10:ℕ)=2+4*2 by decide,pow_add,pow_mul]
      exact mul_le_mul ((by norm_num : (3:ℝ)≤2^2).trans (pow_le_pow_left₀ (by norm_num) hb 2))
        (pow_le_pow_left₀ (inv_nonneg.mpr hr.1.le) hr₀ 2) (sq_nonneg _) (by positivity)
    calc
      _ ≤ (base C)^10*t⁻¹ := mul_le_mul h₁ hi (inv_nonneg.mpr (ht.trans_le (τ_ge C hr.1 t)).le) (by positivity)
      _ = _ := by
        dsimp only [t,B]
        rw [pow_add,mul_inv_rev]
        calc
          _ = ((base C)^10*((base C)^10)⁻¹)*((base C)^target)⁻¹ := by ring
          _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hb₀.ne'),one_mul,inv_pow]
  )
end
end ColdStartV13.V0808GainGridThinFreshENN
#print axioms ColdStartV13.V0808GainGridThinFreshENN.actual
