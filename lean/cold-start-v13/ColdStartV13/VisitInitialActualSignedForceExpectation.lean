import ColdStartV13.VisitInitialFittedForceMean
import ColdStartV13.VisitInitialSignedExpectationFubini

namespace ColdStartV13.VisitInitialActualSignedForceExpectation
open Set Finset MeasureTheory ProbabilityTheory Polynomial InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitInitialFittedForceMean ColdStartV13.VisitInitialSignedExpectationFubini
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitInitialFibreMarkedEnergy ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitGrid ColdStartV13.Quadrature ColdStartV13.QuadratureFit
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
noncomputable section
variable {d n m : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "E" => State d n
local notation "J" => Icc (0:ℝ) (1/2)

/-- Exact same-law Fubini for the physical signed initial force.
The fitted integrand is jointly integrable because it is literally
a finite sum of bounded clock polynomials times the genuine
original output forces at their own physical nodes. -/
theorem actual (μ : Measure E) [IsFiniteMeasure μ] (F : Frame m q L X) (hm : 1≤m)
    (R : X→L[ℝ]ArraySpace n d) (z : E→X)
    (hj : Integrable (fun a : ℝ×E=>inner ℝ (z a.2) (Fout F a.1 a.2.1 (R.adjoint a.2.2)))
      ((volume.restrict (Ioc (0:ℝ) (1/2))).prod μ))
    (hn : ∀t∈J,Integrable (fun y=>inner ℝ (z y) (Fout F t y.1 (R.adjoint y.2))) μ)
    (hi : ∀y,IntervalIntegrable (fun t=>inner ℝ (z y) (Fout F t y.1 (R.adjoint y.2))) volume 0 (1/2)) :
    let out := fun t (y : E)=>inner ℝ (z y) (Fout F t y.1 (R.adjoint y.2))
    let fit := fun t (y : E)=>inner ℝ (z y) (fitted F hm t y.1 (R.adjoint y.2))
    (∫ t in (0:ℝ)..(1/2),∫ y,out t y-fit t y ∂μ)=
      signedFejer m (fun t=>∫ y,out t y ∂μ) := by
  intro out fit
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) (1/2))
  let P := fun (j : Clock m) t=>(cardPoly m hm j).eval (2*t)
  let C := fun (j : Clock m) (y : E)=>inner ℝ (z y) (QF F y.1 (R.adjoint y.2) j)
  have hNode (j : ℕ) : node ((2^m)^2) j/2∈J := by
    unfold node
    exact ⟨by linarith [Real.cos_le_one (angle ((2^m)^2) j)],
      by linarith [Real.neg_one_le_cos (angle ((2^m)^2) j)]⟩
  have hQ (j : Clock m) : Integrable (C j) μ := by
    have h := hn (node ((2^m)^2) j/2) (hNode j)
    exact h.congr (ae_of_all _ (fun y=>congrArg (inner ℝ (z y)) (actual_node_force F y.1 (R.adjoint y.2) j)))
  have hP (j : Clock m) : Integrable (P j) ν := by
    have hh : Continuous (P j) := (cardPoly m hm j).continuous.comp (continuous_const.mul continuous_id)
    exact (hh.intervalIntegrable (μ:=volume) 0 (1/2)).1
  have hFit : Integrable (Function.uncurry fit) (ν.prod μ) := by
    have h := integrable_finsetSum (Finset.univ : Finset (Clock m)) (fun j _=>(hP j).mul_prod (hQ j))
    refine h.congr (ae_of_all _ fun a=>?_ )
    simp [Function.uncurry,fit,fitted,inner_sum,real_inner_smul_right,P,C,QF]
  have hSwap :
      (∫ t in (0:ℝ)..(1/2),∫ y,out t y-fit t y ∂μ)=
        ∫ y,(∫ t in (0:ℝ)..(1/2),out t y-fit t y) ∂μ := by
    simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2)]
    exact integral_integral_swap (hj.sub hFit)
  rw [hSwap,commute μ m out hj (fun j _=>hn _ (hNode j))]
  apply integral_congr_ae
  filter_upwards with y
  simpa only [inner_sub_right] using actual_defect_signed F hm y.1 (R.adjoint y.2) (z y) (hi y)

#print axioms actual
end
end ColdStartV13.VisitInitialActualSignedForceExpectation
