import ColdStartV13.VisitStackAuxiliaryOriginalLocalResidual

namespace ColdStartV13.VisitStackAuxiliaryOriginalLocalLagEnergy
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientLocalNativeLag ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint (pA)
open ColdStartV13.VisitStackAuxiliaryPaidCoordinates
open ColdStartV13.VisitStackPaidRiesz (pairPaid)
open ColdStartV13.VisitStackActualGainLag ColdStartV13.GibbsCurvature
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree
open scoped BigOperators ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- Literal norm and component-square identity at the actual coefficient
endpoint. The order of factors is the manuscript [position, W, G], with
the 1/r price on precisely W and G. Holds before integration. -/
theorem actual (C : Data d) (μ : Measure X) [IsProbabilityMeasure μ] (x : X)
    (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H) (term : Bool)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hp : 10≤p)
    (θ : X→B≃ᵐB) (y : ArraySpace (Total C.p C.H+1) d) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let a₀ := (center C.frame x i.val l y,readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
    let g := VisitLocalLagTableEnergy.gain term C.q
    let M := pairMark (gibbs (scaledPotential C.U C.a)) r g 0 θ a₀ (pA μ β e j y)
    Matches C hr.1 hr.2 term (u i a) θ →
    ∑ b : Option Bool,‖pairPaid r M b‖^2=
      ∑ k : Option Bool×Fin d,(residual μ β e (nativeBare C u i a term .lag x k)
        (localN C u x i a term .lag k) y)^2 := by
  intro l r hr j β e a₀ g M hθ
  rw [←sum_sq hr.1.ne' M]
  apply Finset.sum_congr rfl
  intro k _
  rw [coordinate hr.1.ne' M k]
  exact congrArg (fun x : ℝ=>x^2) (VisitStackAuxiliaryOriginalLocalResidual.actual C μ x u i a term ζ hp θ y k hθ).symm

end
end ColdStartV13.VisitStackAuxiliaryOriginalLocalLagEnergy
#print axioms ColdStartV13.VisitStackAuxiliaryOriginalLocalLagEnergy.actual
