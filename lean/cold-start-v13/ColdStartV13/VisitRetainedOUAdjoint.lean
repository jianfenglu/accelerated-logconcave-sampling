import ColdStartV13.VisitRetainedOUProjection
import ColdStartV13.VisitOUPositionAdjoint

/-! Exact projected reference-adjoint transfer with the position row
retained in the joint law. It avoids switching from the OU projection
to a separate position/momentum disintegration. -/
namespace ColdStartV13.VisitRetainedOUAdjoint
open MeasureTheory ProbabilityTheory Real Filter
open ColdStartV13.GaussianSobolev (V partialD)
open ColdStartV13.WeightedRowBochner (adjoint)
open ColdStartV13.VisitOUPositionAdjoint ColdStartV13.VisitPositionAdjointAverage
open ColdStartV13.VisitRetainedOUProjection ColdStartV13.VisitClockPayoffFubini
open ColdStartV13.OUGradientBudget
open scoped ENNReal Topology
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Γ" => (stdGaussian (V I))
local notation "S" => (V I×V I)
local notation "Ω" => S×V I

set_option maxHeartbeats 250000 in
theorem retained_selected_position_adjoint (ρ : Measure ℝ) [SFinite ρ]
    (μ : Measure S) [IsProbabilityMeasure μ] (t χ : ℝ → ℝ)
    (J : V I → ℝ) (i : I) (f : S → ℝ) (f₀ : ℝ → S → ℝ)
    (R : V I → ℝ → V I → ℝ) (hR : ∀ p o, Differentiable ℝ (fun z => R z p o))
    (hF : MemLp f 2 μ)
    (hProj : ∀ᵐ p ∂ρ, StronglyMeasurable (f₀ p) ∧
      ((μ.prod Γ)[fun z : Ω => f z.1 |
        (inferInstance : MeasurableSpace S).comap (retainedRead (t p))] =ᵐ[μ.prod Γ]
        fun z : Ω => f₀ p (retainedRead (t p) z)))
    (hScore : ∀ᵐ p ∂ρ, StronglyMeasurable (fun y : S => referencePositionScore J i R y.1 p y.2) ∧
      MemLp (fun y : S => referencePositionScore J i R y.1 p y.2) 2 (retainedLower μ (t p)))
    (hProd : Integrable (fun q : ℝ×Ω => f q.2.1*(χ q.1*referencePositionScore J i R
      q.2.1.1 q.1 (retainedRead (t q.1) q.2).2)) (ρ.prod (μ.prod Γ)))
    (hData : ∀ᵐ y : S ∂μ, derivativeEnvelope (ρ.prod Γ) (projectedPositionRows χ t R y.2) y.1) :
    (∫ p, χ p*(∫ o : S, f₀ p o*referencePositionScore J i R o.1 p o.2 ∂retainedLower μ (t p)) ∂ρ) =
      ∫ y : S, f y*adjoint J i (fun x' => ∫ w : ℝ×V I,
        projectedPositionRows χ t R y.2 x' w ∂ρ.prod Γ) y.1 ∂μ := by
  let L := fun q : ℝ×Ω => f q.2.1*(χ q.1*referencePositionScore J i R
      q.2.1.1 q.1 (retainedRead (t q.1) q.2).2)
  have hEL : Integrable (L ∘ exchange) (μ.prod (ρ.prod Γ)) :=
    ((exchange_preserving ρ μ Γ).integrable_comp_emb exchange.measurableEmbedding).mpr hProd
  have hInt :
      (∫ p, χ p*(∫ o : S, f₀ p o*referencePositionScore J i R o.1 p o.2 ∂retainedLower μ (t p)) ∂ρ) =
        ∫ p, ∫ z : Ω, L (p,z) ∂μ.prod Γ ∂ρ := by
    apply integral_congr_ae
    filter_upwards [hProj,hScore,hProd.prod_right_ae] with p hp hS hLp
    have he := (retained_projection_pair μ (t p) f (f₀ p)
      (fun y => referencePositionScore J i R y.1 p y.2) hp.1 hS.1 hF hS.2 hp.2).2.2
    rw [he,integral_prod _ hLp,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change χ p*(f y*(∫ z, referencePositionScore J i R
        (retainedRead (t p) (y,z)).1 p (retainedRead (t p) (y,z)).2 ∂Γ)) =
        ∫ z, f y*(χ p*referencePositionScore J i R y.1 p (retainedRead (t p) (y,z)).2) ∂Γ
      change χ p*(f y*(∫ z, referencePositionScore J i R y.1 p (retainedRead (t p) (y,z)).2 ∂Γ)) = _
      rw [integral_const_mul,integral_const_mul]
      ring
  rw [hInt,←integral_prod L hProd]
  have hSwap := (exchange_preserving ρ μ Γ).integral_comp exchange.measurableEmbedding L
  rw [←hSwap]
  change (∫ q, (L ∘ exchange) q ∂μ.prod (ρ.prod Γ)) = _
  rw [integral_prod _ hEL]
  apply integral_congr_ae
  filter_upwards [hData] with y hy
  obtain ⟨s,b,hs,hMeas,hI,hD,hB,hDom⟩ := hy
  let U := projectedPositionRows χ t R y.2
  have hDer : ∀ᵐ w ∂ρ.prod Γ, ∀ x' ∈ s,
      HasFDerivAt (fun z => U z w) (fderiv ℝ (fun z => U z w) x') x' :=
    ae_of_all _ fun w x' _ => ((hR _ _ x').const_mul _).hasFDerivAt
  have hA := (position_adjoint_average (ρ.prod Γ) J i U
    (fun x' w => fderiv ℝ (fun z => U z w) x') y.1 hs hMeas hI hD hB hDom hDer).2
  change (∫ w : ℝ×V I, f y*(χ w.1*referencePositionScore J i R y.1 w.1
    (retainedRead (t w.1) (y,w.2)).2) ∂ρ.prod Γ) = _
  rw [integral_const_mul,hA]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    let S' := fun x => R x w.1 (retainedRead (t w.1) (y,w.2)).2
    have hD' := ((hR w.1 (retainedRead (t w.1) (y,w.2)).2 y.1).hasFDerivAt.const_mul (χ w.1)).fderiv
    change χ w.1*adjoint J i S' y.1 = adjoint J i (fun x => χ w.1*S' x) y.1
    unfold adjoint partialD
    change _ = χ w.1 • fderiv ℝ S' y.1 at hD'
    rw [hD',smul_apply,smul_eq_mul]
    ring

end
end ColdStartV13.VisitRetainedOUAdjoint

open ColdStartV13.VisitRetainedOUAdjoint
#print axioms retained_selected_position_adjoint
