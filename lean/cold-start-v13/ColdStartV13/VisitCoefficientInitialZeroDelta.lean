import ColdStartV13.VisitCoefficientInitialZeroFibre
import ColdStartV13.VisitFreshInitialResidual
namespace ColdStartV13.VisitCoefficientInitialZeroDelta
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialLagMarkedEnergy
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitCoefficientInitialOmega
open ColdStartV13.VisitCoefficientInitialMaterial ColdStartV13.VisitCoefficientJointFramePrice
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientRetainedRows
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- The true moving-law zero endpoint, not a separately postulated fresh field.
Its exact reference solves the physical scalar ODE; the only errors are the fitted
position and fitted time derivative on the same Gaussian tape. -/
theorem actual (C : Data d) :
    ∃ S : X×X→ℝ→X, (∀ v,S v 0=v.2) ∧ ∀ x t, t∈Icc (0:ℝ) (1/2) →
      let μ := gibbs (scaledPotential C.U C.a)
      let f := GainSkewScalar.axisForce μ (scaledPotential C.U C.a) 1 x t
      let Bfit := B C.frame t x
      let dB := fun z=>deriv (fun u=>B C.frame u x z) t
      (∀ z,HasDerivAt (S (x,z)) (-f (S (x,z) t)) t) ∧
      ∀ (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (p : ℝ), 10≤p →
        deltaEnergy C t Λ ζ 0 x p ≤ ENNReal.ofReal
          (2*C.a^2*(∫ z,‖Bfit z-S (x,z) t‖^2 ∂stdGaussian X) +
           2*(∫ z,‖dB z-deriv (S (x,z)) t‖^2 ∂stdGaussian X)) := by
  have hA : 90≤C.A := by have := C.hA;omega
  obtain ⟨S,hS,h⟩ := VisitFreshInitialResidual.actual hA C.k16 rfl C.cut C.hk C.hU C.hsc C.hlip C.x₀ C.hmode
  refine ⟨S,hS,?_⟩
  intro x t ht μ f Bfit dB
  obtain ⟨hODE,_,hLp,hcost⟩ := h x t ht
  refine ⟨hODE,?_⟩
  intro Λ _ ζ p hp
  have hforce (r : ℝ) : C.frame.force r=meanForce μ (scaledPotential C.U C.a) r := by
    unfold Data.frame ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA C.k16 rfl C.cut = hD
    rcases hD with ⟨_,_,_,_,_,_,_⟩
    rfl
  have he (z : X) : mark C.frame t x z .delta=dB z+f (Bfit z) := by
    simp only [mark,Fout,hforce,f,GainSkewScalar.axisForce,one_mul,dB,Bfit]
  change MemLp (fun z=>dB z+f (Bfit z)) 2 (stdGaussian X) at hLp
  have hI := (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp
  rw [VisitCoefficientInitialZeroFibre.delta_eq C ht Λ ζ x hp]
  simp_rw [he]
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun _=>sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal hcost
end
end ColdStartV13.VisitCoefficientInitialZeroDelta
#print axioms ColdStartV13.VisitCoefficientInitialZeroDelta.actual

