import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808ZeroClockProduct
import ColdStartV13.V0808ZeroClockLaw

/-! The fixed-precision endpoint for the literal physical pairing.
The chart is evaluated at its genuine zero slice and the raw integral
is pushed to the exact old compact observed law. -/
namespace ColdStartV13.V0808ZeroClockMean
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace WithLp
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitNativeAncestralDensity (vol)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (raw mid)
open ColdStartV13.V0808ZeroClockPosition (compact positionRead)
open ColdStartV13.V0808ZeroClockProduct (momentum oldProduct)
open ColdStartV13.V0808ClosedNativeChart (slice)
open ColdStartV13.V0808ClosedNativeProduct (output)
open ColdStartV13.VisitRawFullDensity (fixed_ambient_density)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.FisherHeatPointwise (logDensity logDensity_contDiff)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => X×ArraySpace (n+1) d

theorem momentum_continuous (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hp : ∀z,0<k z)
    (β : ℝ) : Continuous (momentum k β) := by
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  let D := (compL ℝ X (X×X) ℝ).flip (inr ℝ X X)
  have hF : ContDiff ℝ 2 (mid k) := (hk.log (fun z=>(hp z).ne')).comp T.contDiff
  have hEq : momentum k β=fun z=>(toDual ℝ X).symm (β⁻¹ • D (fderiv ℝ (mid k) z)) := by
    funext z
    have h := (((hF.differentiable (by norm_num) z).hasFDerivAt).comp z.2
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) z.1 z.2)).fderiv
    change fderiv ℝ (fun w=>mid k (z.1,w)) z.2=D (fderiv ℝ (mid k) z) at h
    unfold momentum
    rw [h]
  rw [hEq]
  have hD : Continuous (fun z : X×X => D (fderiv ℝ (mid k) z)) :=
    D.continuous.comp' (hF.fderiv_right (m:=1) (by norm_num)).continuous
  have hB : Continuous (fun z : X×X => β⁻¹ • D (fderiv ℝ (mid k) z)) :=
    (continuous_const : Continuous (fun _ : X×X => β⁻¹)).smul hD
  exact (toDual ℝ X).symm.continuous.comp' hB

theorem oldProduct_continuous (P : Measure X) [IsProbabilityMeasure P]
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
    (β : ℝ) : Continuous (oldProduct P k β) := by
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  obtain ⟨_,hA,hAP⟩ := fixed_ambient_density (fun y : X×X=>k (WithLp.toLp 2 y))
    (hk.comp T.contDiff) (fun y=>hkP _)
  have hA' : ContDiff ℝ 2 (fun y=>Real.log (compact k y)) := hA.log (fun y=>(hAP y).ne')
  let D := (compL ℝ X (X×X) ℝ).flip (inl ℝ X X)
  let A := fun x : X=>-logDensity P 1 x
  have hA₂ : ContDiff ℝ 2 A := (logDensity_contDiff P zero_lt_one 2).neg
  have h₁ := (toDual ℝ X).symm.continuous.comp
    (D.continuous.comp (hA'.fderiv_right (m:=1) (by norm_num)).continuous)
  have h₂ := ((toDual ℝ X).symm.continuous.comp (hA₂.fderiv_right (m:=1) (by norm_num)).continuous).comp
    (continuous_fst : Continuous (Prod.fst : X×X→X))
  exact (h₁.add h₂).inner (momentum_continuous k hk hkP β)

theorem actual (C : Data d) (P : Measure X) [IsProbabilityMeasure P]
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
    (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (e : S≃S) (he : ∀y,e y=slice C 0 y)
    (μ : Measure S) (ν : Measure (X×X))
    (hν : ν.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let β := precisionGain p
    let b := observedColumn (spareCompletion η) (Fin.last n) β
    let α := (Real.sqrt (β^2-∑i,(η i)^2))⁻¹
    (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X →
    μ=densityLaw (vol d (n+1)) (raw k b) →
      (∫y,output P (raw k b) α 0 e y ∂μ.map (slice C 0)) =
        ∫z,oldProduct P k β z ∂ν := by
  intro β b α hQ hμ
  have hMap := (V0808ZeroClockLaw.actual b hQ k hk hkP μ hμ ν hν).1
  have hEq : slice (n:=n) C 0=(id:S→S) := funext (V0808ClosedNativeChart.zero C)
  rw [hEq,Measure.map_id]
  have hOut (y : S) : output P (raw k b) α 0 e y=oldProduct P k β (positionRead b y) := by
    have hh := V0808ZeroClockProduct.actual C P k hk hkP η hη hp e he y
    rw [V0808ClosedNativeChart.zero C y] at hh
    exact hh
  have hR : Measurable (positionRead (d:=d) b) :=
    measurable_fst.prodMk ((lift (d:=d) b).adjoint.continuous.measurable.comp measurable_snd)
  calc
    _ = ∫y,oldProduct P k β (positionRead b y) ∂μ := integral_congr_ae (ae_of_all _ hOut)
    _ = _ := by
      rw [←hMap]
      exact (integral_map hR.aemeasurable (oldProduct_continuous P k hk hkP β).aestronglyMeasurable).symm

end
end ColdStartV13.V0808ZeroClockMean

#assert_standard_axioms ColdStartV13.V0808ZeroClockMean.momentum_continuous
#print axioms ColdStartV13.V0808ZeroClockMean.momentum_continuous
#assert_standard_axioms ColdStartV13.V0808ZeroClockMean.oldProduct_continuous
#print axioms ColdStartV13.V0808ZeroClockMean.oldProduct_continuous
#assert_standard_axioms ColdStartV13.V0808ZeroClockMean.actual
#print axioms ColdStartV13.V0808ZeroClockMean.actual
