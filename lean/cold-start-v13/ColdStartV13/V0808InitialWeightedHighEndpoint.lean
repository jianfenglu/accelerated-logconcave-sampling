import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialNativeHighPayment
import ColdStartV13.V0808InitialMomentumOnChart
import ColdStartV13.V0808InitialNativeWeightedPhysicalPoint
import ColdStartV13.VisitGaussianDirection

/-! Original high-precision, actual H_N contribution. The retained
read uses the already-selected likelihood and padded chart, and the
root multiplier stays the exact native inverse at that time. -/
namespace ColdStartV13.V0808InitialWeightedHighEndpoint
open Set MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw (phaseLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808InitialNativeAugmentedHessian (hNRoot)
open ColdStartV13.V0808InitialNativeSideHeat (potential)
open ColdStartV13.V0808InitialNativeMultiplier (multiplier)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.V0808InitialNativePrior (prior)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.V0808InitialHighNumeric (weight weight_nonneg)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem point (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (D : X→X≃X) (hD : ∀x z,D x z=B C.frame t x z)
    {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (w x v : X) (r : ℝ) (hr : r^2≤1) :
    let J := potential C t w
    let hJ := (V0808InitialNativeSideHeat.actual C ht w).1
    ‖hNRoot J hJ (multiplier D s w) x (r • v)‖^2≤weight C*‖v‖^2 := by
  intro J hJ
  obtain ⟨D',hD',hWeight⟩ := V0808InitialNativeWeightedRootPoint.actual C ht
  have hDE : D'=D := funext (fun y=>Equiv.ext (fun z=>(hD' y z).trans (hD y z).symm))
  rw [hDE] at hWeight
  have hu := (V0808InitialNativeHessian.actual C ht (x+t • w)).2.2 v
  have hm : 0≤(12*priceC C.q)^2*C.a := mul_nonneg (sq_nonneg _) C.pars.1.le
  have hsum : inner ℝ v (V0808InitialNativeHessian.matrix C t (x+t • w) v)+
      (12*priceC C.q)^2*C.a*initialGram C.frame (prior C) (x,(D x).symm w) v v≤weight C*‖v‖^2 := by
    calc
      _≤C.a*‖v‖^2+((12*priceC C.q)^2*C.a)*((21*C.q⁻¹^2*C.a)*‖v‖^2) :=
        add_le_add hu.2 (mul_le_mul_of_nonneg_left (V0808InitialNativeInitialBank.cap C x ((D x).symm w) v) hm)
      _=_ := by unfold weight; ring
  exact (hWeight s hs w x v r).trans
    ((mul_le_mul_of_nonneg_left hsum (sq_nonneg r)).trans
      (mul_le_of_le_one_left (mul_nonneg (weight_nonneg C) (sq_nonneg _)) hr))

/-- Uniform through the literal p_*+6. The complete charge is evaluated
on the same selected native padded chart before applying the dimension-free
bound, so this is also valid on the actual retained high OU pushforward. -/
theorem actual (C : Data d) (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ)
    (step H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows C.p H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1)
    (P : Measure X) [IsProbabilityMeasure P]
    (hKL : klDiv (phaseLaw C.frame depth ξ hist (step+1)) (P.prod (stdGaussian X))≠⊤)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (D : X→X≃X) (hD : ∀x z,D x z=B C.frame t x z)
    {p : ℝ} (hp : 10≤p) (hpU : p≤endPoint C.L+6)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    let β := precisionGain p
    let ρ := momentumObservedLaw Λ β (√(1-β^2))
    let n := (paddedRows C.p H nw g₁ g₂).length
    let η := reduced (paddedCoeff C.p H nw g₁ g₂) ζ
    let b := observedColumn (spareCompletion η) (Fin.last n) β
    let r := √(β^2-∑ i,(η i)^2)
    ρ.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    ∀ (E : State d (n+1)≃State d (n+1)),Continuous E → Continuous E.symm →
      let μ := (rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ p).map E
      let z := momentum k β ∘ (rawRead b ∘ E.symm)
      let s := sampleLength (1/16) g₁ g₂
      let K := ENNReal.ofReal ((klDiv Λ (P.prod (stdGaussian X))).toReal-(klDiv Λ.fst P).toReal)
      let payoff := fun y : State d (n+1)=>
        let w := readBlock (0:Fin (n+1)) y.2
        let J := potential C t w
        let hJ := (V0808InitialNativeSideHeat.actual C ht w).1
        ENNReal.ofReal (‖hNRoot J hJ (multiplier D s w) y.1 (r • z y)‖^2)
      (∫⁻ y,payoff y ∂μ)≤ENNReal.ofReal ((C.q⁻¹)^106)*K := by
  intro Λ β ρ n η b r hK E hE hI μ z s K payoff
  have hs : s∈Icc (0:ℝ) (1/16) := VisitGaussianDirection.sampleLength_small g₁ g₂
  have hβ₂ : β^2≤1 := (precisionGain_bounds hp).2.2
  have hr : r^2≤1 := by
    have hh : β^2-∑ i,(η i)^2≤1 :=
      (sub_le_self _ (Finset.sum_nonneg (fun _ _=>sq_nonneg _))).trans hβ₂
    have hr₁ : r≤1 := Real.sqrt_le_one.mpr hh
    exact pow_le_one₀ (Real.sqrt_nonneg _) hr₁
  have hz : (∫⁻ y,ENNReal.ofReal (‖z y‖^2) ∂μ)≤ENNReal.ofReal (3*p)*K :=
    (V0808InitialMomentumOnChart.actual C.frame depth ξ hist step H nw time C.p1 g₁ g₂
      paths hpaths ζ hζ₀ hζ₁ P hKL hp k hk hkP hK E hE hI).2
  have hPt (y : State d (n+1)) :
      payoff y≤ENNReal.ofReal (weight C)*ENNReal.ofReal (‖z y‖^2) := by
    rw [←ENNReal.ofReal_mul (weight_nonneg C)]
    exact ENNReal.ofReal_le_ofReal (point C ht D hD hs (readBlock (0:Fin (n+1)) y.2) y.1 (z y) r hr)
  calc
    _≤∫⁻ y,ENNReal.ofReal (weight C)*ENNReal.ofReal (‖z y‖^2) ∂μ := lintegral_mono hPt
    _=ENNReal.ofReal (weight C)*(∫⁻ y,ENNReal.ofReal (‖z y‖^2) ∂μ) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _≤ENNReal.ofReal (weight C)*(ENNReal.ofReal (3*p)*K) := mul_le_mul' le_rfl hz
    _≤_ := by
      rw [←mul_assoc,←ENNReal.ofReal_mul (weight_nonneg C)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (V0808InitialHighNumeric.actual C hpU)) le_rfl

end
end ColdStartV13.V0808InitialWeightedHighEndpoint

#assert_standard_axioms ColdStartV13.V0808InitialWeightedHighEndpoint.point
#assert_standard_axioms ColdStartV13.V0808InitialWeightedHighEndpoint.actual
#print axioms ColdStartV13.V0808InitialWeightedHighEndpoint.point
#print axioms ColdStartV13.V0808InitialWeightedHighEndpoint.actual
