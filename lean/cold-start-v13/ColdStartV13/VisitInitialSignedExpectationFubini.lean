import ColdStartV13.VisitInitialSignedNeumann
import Mathlib.MeasureTheory.Integral.Prod

namespace ColdStartV13.VisitInitialSignedExpectationFubini
open MeasureTheory Set Filter Finset
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitController ColdStartV13.Quadrature
open scoped BigOperators ENNReal
noncomputable section

/-- Apply the true signed Fejér functional before or after expectation
on a single fixed input law. In the manuscript this law is the unchanged
finite-p tagged raw array, not a law separately chosen per t. -/
theorem commute {E : Type*} [MeasurableSpace E] (μ : Measure E) [SFinite μ]
    (m : ℕ) (g : ℝ→E→ℝ)
    (hD : Integrable (Function.uncurry g) ((volume.restrict (Ioc (0:ℝ) (1/2))).prod μ))
    (hN : ∀i∈range ((2^m)^2+1), Integrable (g (node ((2^m)^2) i/2)) μ) :
    signedFejer m (fun t=>∫ y,g t y ∂μ) =
      ∫ y,signedFejer m (fun t=>g t y) ∂μ := by
  let J := volume.restrict (Ioc (0:ℝ) (1/2))
  let F := fun y=>∫ t,g t y ∂J
  let q := fun i=>node ((2^m)^2) i/2
  let w := fun i=>((1/2:ℝ)*fejer (gridN m) i)
  let R := fun y=>∑ i∈range ((2^m)^2+1), w i*g (q i) y
  have hF : Integrable F μ := hD.integral_prod_right
  have hR : Integrable R μ := integrable_finsetSum _ (fun i hi=>(hN i hi).const_mul (w i))
  have hT :
    (∫ t in (0:ℝ)..(1/2),∫ y,g t y ∂μ) = ∫ y,F y ∂μ := by
    rw [intervalIntegral.integral_of_le (show (0:ℝ)≤1/2 by norm_num)]
    exact integral_integral_swap hD
  have hA :
    (∑ i∈range ((2^m)^2+1),w i*(∫ y,g (q i) y ∂μ)) = ∫ y,R y ∂μ := by
    rw [show (∫ y,R y ∂μ)=∑ i∈range ((2^m)^2+1),∫ y,w i*g (q i) y ∂μ
      from integral_finsetSum _ (fun i hi=>(hN i hi).const_mul (w i))]
    simp_rw [integral_const_mul]
  change (∫ t in (0:ℝ)..(1/2),∫ y,g t y ∂μ)-
    (∑ i∈range ((2^m)^2+1),w i*(∫ y,g (q i) y ∂μ)) =
    ∫ y,signedFejer m (fun t=>g t y) ∂μ
  rw [hT,hA,←integral_sub hF hR]
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>by
    change F y-R y=(∫ t in (0:ℝ)..(1/2),g t y)-R y
    rw [intervalIntegral.integral_of_le (show (0:ℝ)≤1/2 by norm_num)])

theorem cancel_ae {E : Type*} [MeasurableSpace E] (μ : Measure E) [SFinite μ]
    (m : ℕ) (g : ℝ→E→ℝ)
    (hD : Integrable (Function.uncurry g) ((volume.restrict (Ioc (0:ℝ) (1/2))).prod μ))
    (hN : ∀i∈range ((2^m)^2+1), Integrable (g (node ((2^m)^2) i/2)) μ)
    (h0 : ∀ᵐ y ∂μ,signedFejer m (fun t=>g t y)=0) :
    signedFejer m (fun t=>∫ y,g t y ∂μ)=0 := by
  rw [commute μ m g hD hN,integral_congr_ae h0,integral_zero]

#print axioms commute
#print axioms cancel_ae
end
end ColdStartV13.VisitInitialSignedExpectationFubini
