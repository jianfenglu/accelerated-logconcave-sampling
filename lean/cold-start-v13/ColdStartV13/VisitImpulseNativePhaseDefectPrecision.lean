import ColdStartV13.VisitImpulseSourceEntropy
import ColdStartV13.VisitImpulseEntropyFollow

namespace ColdStartV13.VisitImpulseNativePhaseDefectPrecision
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitImpulseSourceEntropy ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePrecisionSpeed
noncomputable section
universe u

/-- The actual static entropy source keeps position first. Exposing its
finite precision changes only the old spare, not the phase prior or
which marginal is the position. -/
theorem actual {R : Type u} [MeasurableSpace R] {d n : ℕ}
    (B : R→ArraySpace (n+1) d) (hB : Measurable B)
    (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128)
    (P : Measure (Space d×Space d)) [IsProbabilityMeasure P]
    (τ : Measure R) [IsProbabilityMeasure τ]
    (D : State d (n+1)→ℝ) (hm : Measurable D)
    (hD : ∀x y,D (x+atom (Fin.last n) y)=D x)
    {p : ℝ} (hp : 10≤p) :
    let J := Fin.last n
    let Q := lift (d:=d) (spareCompletion η)
    let a := spareGain (spareCompletion η) J (precisionGain p)
    let P₁ := liftInput P τ B Q
    let Pp := (P.prod (τ.prod (stdGaussian (Space d)))).map
      (fun z : (Space d×Space d)×(R×Space d)=>
        (z.1.1,attenuateSample Q (lift (basis J)) a (Real.sqrt (1-a^2))
          z.1.2 (B z.2.1,z.2.2)))
    (∫ z,D z ∂P₁)=∫ z,D z ∂Pp := by
  intro J Q a P₁ Pp
  let X := Space d
  let ρ := P.map (Prod.swap : X×X→X×X)
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let f₁ (z : (X×X)×R) : State d (n+1) :=
    (z.1.2,replaceProjection Q z.1.1 (B z.2))
  let f₂ (z : (X×X)×(R×X)) : State d (n+1) :=
    (z.1.2,attenuateSample Q (lift (basis J)) a (Real.sqrt (1-a^2))
      z.1.1 (B z.2.1,z.2.2))
  have hf₁ : Measurable f₁ := by unfold f₁ replaceProjection; fun_prop
  have hf₂ : Measurable f₂ := by unfold f₂ attenuateSample replaceProjection; fun_prop
  have hswap {S : Type u} [MeasurableSpace S] (σ : Measure S) [IsProbabilityMeasure σ] :
      ρ.prod σ = (P.prod σ).map (Prod.map Prod.swap id) := by
    calc
      ρ.prod σ = (P.map Prod.swap).prod (σ.map id) := by rw [Measure.map_id]
      _ = _ := Measure.map_prod_map P σ measurable_swap measurable_id
  have h := VisitImpulseDefectPrecision.unchanged B hB η hη
    (Equiv.refl (State d (n+1))) continuous_id continuous_id
    (fun _=>rfl) (fun _ _=>rfl) ρ τ D hm hD hp
  change (∫ z,D z ∂((ρ.prod τ).map f₁))=
    ∫ z,D z ∂((ρ.prod (τ.prod (stdGaussian X))).map f₂) at h
  let S₁ : (X×X)×R → (X×X)×R := Prod.map Prod.swap id
  let S₂ : (X×X)×(R×X) → (X×X)×(R×X) := Prod.map Prod.swap id
  have hS₁ : Measurable S₁ := measurable_swap.prodMap measurable_id
  have hS₂ : Measurable S₂ := measurable_swap.prodMap measurable_id
  let τ' := τ.prod (stdGaussian X)
  have hL : ((ρ.prod τ).map f₁)=P₁ := calc
    _ = ((P.prod τ).map S₁).map f₁ :=
      congrArg (fun μ : Measure ((X×X)×R)=>μ.map f₁) (hswap τ)
    _ = (P.prod τ).map (f₁ ∘ S₁) := Measure.map_map hf₁ hS₁
    _ = _ := rfl
  have hR : ((ρ.prod τ').map f₂)=Pp := calc
    _ = ((P.prod τ').map S₂).map f₂ :=
      congrArg (fun μ : Measure ((X×X)×(R×X))=>μ.map f₂) (hswap τ')
    _ = (P.prod τ').map (f₂ ∘ S₂) := Measure.map_map hf₂ hS₂
    _ = _ := rfl
  exact (congrArg (fun μ : Measure (State d (n+1))=>∫ z,D z ∂μ) hL).symm.trans
    (h.trans (congrArg (fun μ : Measure (State d (n+1))=>∫ z,D z ∂μ) hR))

end
end ColdStartV13.VisitImpulseNativePhaseDefectPrecision
#print axioms ColdStartV13.VisitImpulseNativePhaseDefectPrecision.actual
