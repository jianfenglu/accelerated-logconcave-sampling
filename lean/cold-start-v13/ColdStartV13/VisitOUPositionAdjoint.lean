import ColdStartV13.VisitOUPrecisionPair
import ColdStartV13.VisitPositionAdjointAverage

/-! The projected signed position-adjoint term on a true momentum
window equals the upper mark paired with the reference adjoint of
its actual precision × Gaussian average. -/
namespace ColdStartV13.VisitOUPositionAdjoint

open MeasureTheory ProbabilityTheory Real Filter Set
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.WeightedRowBochner (adjoint)
open ColdStartV13.OUIntegratedMark ColdStartV13.OUGradientBudget
open ColdStartV13.VisitOUPrecisionPair ColdStartV13.VisitPositionAdjointAverage
open scoped ENNReal Topology
noncomputable section
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
local notation "Γ" => (stdGaussian (V I))

def derivativeEnvelope (μ : Measure Ω) (R : V I → Ω → ℝ) (x : V I) : Prop :=
  ∃ s : Set (V I), ∃ b : Ω → ℝ,
    s ∈ 𝓝 x ∧ (∀ᶠ x' in 𝓝 x, AEStronglyMeasurable (R x') μ) ∧ Integrable (R x) μ ∧
    AEStronglyMeasurable (fun y => fderiv ℝ (fun z => R z y) x) μ ∧ Integrable b μ ∧
    ∀ᵐ y ∂μ, ∀ x' ∈ s, ‖fderiv ℝ (fun z => R z y) x'‖ ≤ b y

def projectedPositionRows (χ t : ℝ → ℝ) (R : V I → ℝ → V I → ℝ) (y : V I)
    (x' : V I) (w : ℝ×V I) : ℝ :=
  χ w.1*R x' w.1 (observedPair (t w.1) (y,w.2))

def referencePositionScore (J : V I → ℝ) (i : I) (R : V I → ℝ → V I → ℝ)
    (x : V I) (p : ℝ) (o : V I) : ℝ :=
  adjoint J i (fun z => R z p o) x

private theorem adjoint_const_mul {J U : V I → ℝ} {x : V I} (hU : DifferentiableAt ℝ U x)
    (i : I) (c : ℝ) :
    adjoint J i (fun z => c*U z) x = c*adjoint J i U x := by
  have hD := (hU.hasFDerivAt.const_mul c).fderiv
  unfold adjoint partialD
  rw [hD,smul_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 270000 in
theorem actual_projected_position_adjoint (ρ : Measure ℝ) [SFinite ρ]
    (ν : Measure (V I)) [IsProbabilityMeasure ν] (t χ : ℝ → ℝ)
    (J : V I → ℝ) (i : I) (x : V I) (f : V I → ℝ)
    (R : V I → ℝ → V I → ℝ) (hR : ∀ p o, Differentiable ℝ (fun z => R z p o))
    (hf : StronglyMeasurable f) (hF : MemLp f 2 ν)
    (hG : ∀ᵐ p ∂ρ, 0 < t p ∧ StronglyMeasurable (referencePositionScore J i R x p) ∧
      MemLp (referencePositionScore J i R x p) 2 ((ν.prod Γ).map (observedPair (t p))))
    (hK : Integrable (fun q : ℝ×(V I×V I) => χ q.1*referencePositionScore J i R x q.1
      (observedPair (t q.1) q.2)) (ρ.prod (ν.prod Γ)))
    (hProd : Integrable (fun q : ℝ×(V I×V I) => f q.2.1*(χ q.1*referencePositionScore J i R x q.1
      (observedPair (t q.1) q.2))) (ρ.prod (ν.prod Γ)))
    (hData : ∀ᵐ y ∂ν, derivativeEnvelope (ρ.prod Γ) (projectedPositionRows χ t R y) x) :
    (∫ p, χ p*(∫ o, ouMark ν f (t p) o*referencePositionScore J i R x p o
      ∂(ν.prod Γ).map (observedPair (t p))) ∂ρ) =
      ∫ y, f y*adjoint J i (fun x' => ∫ w : ℝ×V I, projectedPositionRows χ t R y x' w ∂ρ.prod Γ) x ∂ν := by
  rw [ou_precision_weighted_pair ρ ν t χ f (referencePositionScore J i R x) hf hF hG hK hProd]
  apply integral_congr_ae
  filter_upwards [hData] with y hy
  obtain ⟨s,b,hs,hMeas,hI,hD,hB,hDom⟩ := hy
  let U := projectedPositionRows χ t R y
  have hDer : ∀ᵐ w ∂ρ.prod Γ, ∀ x' ∈ s,
      HasFDerivAt (fun z => U z w) (fderiv ℝ (fun z => U z w) x') x' :=
    ae_of_all _ fun w x' _ => ((hR _ _ x').const_mul _).hasFDerivAt
  have hA := (position_adjoint_average (ρ.prod Γ) J i U
    (fun x' w => fderiv ℝ (fun z => U z w) x') x hs hMeas hI hD hB hDom hDer).2
  rw [hA]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    change χ w.1*adjoint J i (fun z => R z w.1 (observedPair (t w.1) (y,w.2))) x =
      adjoint J i (fun z => χ w.1*R z w.1 (observedPair (t w.1) (y,w.2))) x
    exact (adjoint_const_mul (hR _ _ x) i _).symm

end
end ColdStartV13.VisitOUPositionAdjoint

open ColdStartV13.VisitOUPositionAdjoint
#print axioms actual_projected_position_adjoint
