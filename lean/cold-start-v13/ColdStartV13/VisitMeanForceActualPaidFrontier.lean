import ColdStartV13.VisitMeanForceChosenPressurePlan
import ColdStartV13.VisitMeanForceFrontierPressure
import ColdStartV13.VisitMeanForcePressureActionOuter

namespace ColdStartV13.VisitMeanForceActualPaidFrontier
open Set Finset MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid ColdStartV13.VisitMeanForcePhysicalImpulse
open ColdStartV13.VisitMeanForcePressureGeometry (prior rootOf path_length)
open ColdStartV13.VisitMeanForcePressureActionBill (bill)
open ColdStartV13.VisitMeanForceChosenGainSpec (Q physical)
open ColdStartV13.VisitCoefficientFreshPhysicalCenter (center)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.HeatFlowVelocity
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- At an original observed X and physical length, average the actual
paid fitted/reference plans over exactly the finite native frontier.
Their selection is pointwise in x and p. Only a finite clock schedule
is selected ahead of time; the actual cost observable is independent
of a choice of all the couplings. -/
theorem actual : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (ζ : Reduction C.p C.H) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
      (ξ : ℝ), 0<ξ → ξ≤1/2 →
    ∃ u : Index C.p (C.H-1)→C.ClockChoice,
    ∀x : Space d,∀{S p : ℝ}, S∈Set.Icc (0:ℝ) (1/16) → 10≤p →
    let B := ENNReal.ofReal (16*Real.exp 1*C.q⁻¹^2*C.a*((base C)⁻¹)^2)
    VisitMeanForceFrontierPressure.pressure C ζ (Λ.condKernel x) x S ξ≤
       ∑i,ENNReal.ofReal (weight i)*(2*bill C (u i) ζ Λ ξ (S,x,p)+8*B) := by
  classical
  obtain ⟨Amin,hPlan⟩ := VisitMeanForceChosenPressurePlan.actual
  refine ⟨Amin,?_⟩
  intro d C hA ζ Λ hΛ ξ hξ hξ₁
  let I := Index C.p (C.H-1)
  let hPer := fun i : I=>hPlan C hA ζ Λ (rootOf i) (entry i).1.2
    (path_length i).le ξ hξ.le (hξ₁.trans (by norm_num))
  let u := fun i:I=>Classical.choose (hPer i)
  refine ⟨u,?_⟩
  intro x S p hS hp B
  refine VisitMeanForceFrontierPressure.actual C ζ (Λ.condKernel x) x S hξ
    (fun i=>2*bill C (u i) ζ Λ ξ (S,x,p)+8*B) ?_
  intro i
  let k := rootOf i
  let l := (entry i).1.2
  let r := radius C.q k.val l
  let g := C.frame.force r
  have hr := VisitMeanForceZeroGainReferenceLaws.radius_open C k l
  have hHeat : heatPotential (prior C) (r^2)=
      ColdStartV13.GaussianConvolution.smoothedPotential (prior C) r := by
    rw [heatPotential_eq_smoothed _ (sq_pos_of_pos hr.1),Real.sqrt_sq hr.1.le]
  have hGradient := (VisitMeanForcePressureGeometry.curved C hr.1 hr.2.le).2.2.2.2
  have hForce : g=Q C k l := by
    change C.frame.force r=gradient (ColdStartV13.GaussianConvolution.smoothedPotential (prior C) r)
    rw [←hHeat]
    exact hGradient
  have hBound := Classical.choose_spec (hPer i) x hS hp
  obtain ⟨M,hMP,hM₀,hM₁,hMCost⟩ := hBound
  let _ : IsProbabilityMeasure M := hMP
  let f := center (H:=C.H) C.frame x k.val l
  have hPhys (y : ArraySpace (Total C.p C.H+1) d) :
      physical C k l ξ x y=ξ • f y+Q C k l (f y) := rfl
  have hEq (z : ArraySpace (Total C.p C.H+1) d×Space d) :
      physical C k l ξ x z.1-(ξ • z.2+Q C k l z.2)=
        ξ • f z.1+g (f z.1)-ξ • z.2-g z.2 := by
    rw [hPhys,←hForce,sub_add_eq_sub_sub]
  have hC : (∫⁻z,ENNReal.ofReal (‖ξ • f z.1+g (f z.1)-ξ • z.2-g z.2‖^2) ∂M)≤
      2*bill C (u i) ζ Λ ξ (S,x,p)+8*B :=
    (lintegral_congr fun z=>congrArg (fun v : Space d=>ENNReal.ofReal (‖v‖^2)) (hEq z)).symm.trans_le hMCost
  exact VisitMeanForcePhysicalPaidLeaf.actual C ζ (Λ.condKernel x) k l x
    hS hp hξ hξ₁ M hM₀ hM₁ _ hC

#print axioms actual
end
end ColdStartV13.VisitMeanForceActualPaidFrontier
