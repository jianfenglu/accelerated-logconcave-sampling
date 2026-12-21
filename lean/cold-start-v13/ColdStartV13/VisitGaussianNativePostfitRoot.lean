import ColdStartV13.VisitGaussianInitialUnderAngularMoment

open Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid
open ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.VisitGaussianInitialMismatch
open ColdStartV13.VisitGaussianInitialScalarReduction (trueCenter)
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitInitialMarkedReadWeights
namespace ColdStartV13.VisitGaussianNativePostfitRoot
noncomputable section
variable {ι:Type} [Fintype ι] {p:ℕ} {q L:ℝ}
local notation "E" => V ι

/-- Exact renderer for any original padded root row, not only the endpoint. -/
theorem at_node (F:Frame p q L E) (x z:E) (i:Clock p):
    let t:=VisitGaussianInitialScalarReduction.time p i
    x+t • readout F t x false z=F.rootSolve x z i:=by
  intro t
  have h:=initial_at_node F (identityReads p E) (x,z) i
  have et:2*t=node ((2^p)^2) i:=by dsimp [t,VisitGaussianInitialScalarReduction.time];ring
  change x+t • initialB F (identityReads p E) (2*t) (x,z)=F.rootSolve x z i
  rw [et]
  exact h

/-- The true initial scalar-position error controls both the native node
center and its actual same-width force, without any extra fresh premise. -/
theorem node (F:Frame p q L E) (x:E) (S:ℝ→E→E) (μ:Measure E) (i:Clock p) (e:ℝ):
    let t:=VisitGaussianInitialScalarReduction.time p i
    let D:=fun z=>readout F t x false z-S t z
    let Y:=trueCenter p x S i
    let DC:=fun z=>F.rootSolve x z i-Y z
    let DQ:=fun z=>F.force (rootRadius p i) (F.rootSolve x z i)-F.force (rootRadius p i) (Y z)
    MemLp D 2 μ → rms μ D ≤ e →
    (MemLp DC 2 μ ∧ rms μ DC≤t*e) ∧
      (MemLp DQ 2 μ ∧ rms μ DQ≤(F.lip:ℝ)*(t*e)):=by
  intro t D Y DC DQ mD hD
  have ht:0≤t:=div_nonneg (node_mem_unitInterval ((2^p)^2) i).1 (by norm_num)
  have eC:DC=t • D:=by
    funext z
    change F.rootSolve x z i-(x+t • S t z)=t • (readout F t x false z-S t z)
    rw [←at_node F x z i,smul_sub]
    abel
  have mC:MemLp DC 2 μ:=by rw [eC];exact mD.const_smul _
  have kC:rms μ DC≤t*e:=by
    change VisitRMS.rms μ DC≤t*e
    rw [eC,VisitRMS.rms_smul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hD ht
  have hfit:Continuous (fun z:E=>F.rootSolve x z i):=by
    have h:Continuous (fun z:E=>x+t • readout F t x false z):=
      continuous_const.add ((continuous_const:Continuous (fun _:E=>t)).smul
        (VisitGaussianRootSolved.continuous_read F x t false))
    exact h.congr (fun z=>at_node F x z i)
  have yM:AEStronglyMeasurable Y μ:=by
    have h:=hfit.aestronglyMeasurable.sub mC.aestronglyMeasurable
    exact h.congr (ae_of_all _ (fun z=>by dsimp [DC];abel))
  have hLip:=F.root_force_lip i
  have qM:AEStronglyMeasurable DQ μ:=
    (hLip.continuous.comp_aestronglyMeasurable hfit.aestronglyMeasurable).sub
      (hLip.continuous.comp_aestronglyMeasurable yM)
  have hQ(z:E):‖DQ z‖≤(F.lip:ℝ)*‖DC z‖:=hLip.norm_sub_le _ _
  have mQ:MemLp DQ 2 μ:=(mC.const_smul (F.lip:ℝ)).of_le qM (ae_of_all _ (fun z=>by
    change ‖DQ z‖≤‖(F.lip:ℝ) • DC z‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg F.lip.coe_nonneg]
    exact hQ z))
  exact ⟨⟨mC,kC⟩,⟨mQ,(mono_lip μ F.lip DQ DC mQ mC hQ).trans (mul_le_mul_of_nonneg_left kC F.lip.coe_nonneg)⟩⟩
end
end ColdStartV13.VisitGaussianNativePostfitRoot

#print axioms ColdStartV13.VisitGaussianNativePostfitRoot.node
