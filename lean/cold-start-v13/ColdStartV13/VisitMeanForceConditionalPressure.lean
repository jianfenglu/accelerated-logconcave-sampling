import ColdStartV13.VisitMeanForceHeatCoupling

namespace ColdStartV13.VisitMeanForceConditionalPressure
open Set Finset MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.HeatFlowVelocity ColdStartV13.HeatTail
open ColdStartV13.ScoreAlgebra ColdStartV13.ShiftedPlaneAlgebra
open ColdStartV13.VisitMeanForceWeightedGap ColdStartV13.VisitMeanForceHeatCoupling
noncomputable section

variable {E Ω I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω] [Fintype I]

/-- Terminal pressure at one actual conditional X value and one sampled
length. The two marginals of each leaf coupling are the original
lower-heat posterior and the live physical leaf law; the expectation
uses exactly that live marginal. This packages the implication from the
original leaf transport costs to the actual weighted conditional force,
without assuming a phase-score bound or an abstract supporting plane. -/
theorem actual (ρ : Measure E) [IsProbabilityMeasure ρ] (z : E) {ξ : ℝ} (hξ : 0<ξ)
    (s : I→ℝ) (hs₀ : ∀i,0<s i) (hs₁ : ∀i,s i<1)
    (hwindow : ∀i,2*ξ*(1-s i)≤1)
    (w : I→ℝ) (hw : ∀i,0≤w i) (hw₁ : ∑i,w i=1)
    (μ : I→Measure Ω) [∀i,IsProbabilityMeasure (μ i)]
    (X Y : I→Ω→E) (hX : ∀i,Measurable (X i)) (hY : ∀i,Measurable (Y i))
    (lawY : I→Measure E) (hYLaw : ∀i,(μ i).map (Y i)=lawY i)
    (hXLaw : ∀i,(μ i).map (X i)=posterior (heatLaw ρ (s i)) (1-s i) z)
    (m : I→ℝ) (L : I→NNReal) (hm : ∀i,0<m i)
    (hSC : ∀i,StrongConvexOn (univ : Set E) (m i) (heatPotential ρ (s i)))
    (hLip : ∀i,LipschitzWith (L i) (fderiv ℝ (heatPotential ρ (s i))))
    (hQ : ∀i,Integrable (gradient (heatPotential ρ (s i))) (lawY i))
    (hCost : ∀i,MemLp (fun ω=>ξ • Y i ω+gradient (heatPotential ρ (s i)) (Y i ω)-
      ξ • X i ω-gradient (heatPotential ρ (s i)) (X i ω)) 2 (μ i)) :
    let J := heatPotential ρ 1
    let g := ∑i,w i • (∫ y,gradient (heatPotential ρ (s i)) y ∂lawY i)
    finiteConjugate J g ∧
      ξ*forceGap J z (gradient J z) g ξ≤∑i,w i*(∫ ω,
        ‖ξ • Y i ω+gradient (heatPotential ρ (s i)) (Y i ω)-
          ξ • X i ω-gradient (heatPotential ρ (s i)) (X i ω)‖^2 ∂μ i) := by
  classical
  intro J g
  let Q := fun i=>gradient (heatPotential ρ (s i))
  let q := fun i=>∫ y,Q i y ∂lawY i
  let C := fun i (ω : Ω)=>ξ • Y i ω+ Q i (Y i ω)-ξ • X i ω-Q i (X i ω)
  let R := fun i=>∫ ω,‖C i ω‖^2 ∂μ i
  have hLocal (i : I) : finiteConjugate J (q i) ∧
      ξ*forceGap J z (gradient J z) (q i) ξ≤R i := by
    have hQ' : Integrable (Q i) ((μ i).map (Y i)) := (hYLaw i).symm ▸ hQ i
    have hI : Integrable (fun ω=>Q i (Y i ω)) (μ i) :=
      (integrable_map_measure hQ'.aestronglyMeasurable (hY i).aemeasurable).mp hQ'
    have hEq : (∫ω,Q i (Y i ω) ∂μ i)=q i := by
      dsimp [q]
      rw [←hYLaw i,integral_map (hY i).aemeasurable hQ'.aestronglyMeasurable]
    have h := leaf ρ (hs₀ i) (sub_pos.mpr (hs₁ i)) hξ (hwindow i) z
      (X i) (Y i) (hX i) (hY i) (hm i) (hSC i) (hLip i) (hXLaw i) hI (hCost i)
    have hs : s i+(1-s i)=1 := by ring
    have h' : finiteConjugate (heatPotential ρ (s i+(1-s i))) (∫ω,Q i (Y i ω) ∂μ i) ∧
        ξ*forceGap (heatPotential ρ (s i+(1-s i))) z
          (gradient (heatPotential ρ (s i+(1-s i))) z) (∫ω,Q i (Y i ω) ∂μ i) ξ≤R i := h
    rw [hs,hEq] at h'
    exact h'
  have hW := weighted J z (gradient J z) hξ w hw hw₁ q (fun i=>(hLocal i).1)
  refine ⟨hW.1,?_⟩
  calc
    _ ≤ ξ*(∑i,w i*forceGap J z (gradient J z) (q i) ξ) :=
      mul_le_mul_of_nonneg_left hW.2 hξ.le
    _ = ∑i,w i*(ξ*forceGap J z (gradient J z) (q i) ξ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑i,w i*R i := Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hLocal i).2 (hw i))

#print axioms actual
end
end ColdStartV13.VisitMeanForceConditionalPressure
