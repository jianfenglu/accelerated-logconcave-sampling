import ColdStartV13.VisitGaussianNativeCenterTransfer

open Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid
open ColdStartV13.VisitController ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitGaussianInitialMismatch (rms)
open ColdStartV13.VisitGaussianLocalMismatch
namespace ColdStartV13.VisitGaussianNativeLocalCenterTransfer
noncomputable section
variable {d p:ℕ} {q L r:ℝ}
local notation "E" => V (Fin d)
local notation "Ω" => E×E

/-- Retain both rowwise local stability bounds for the actual trivariate
child table. The assumptions and original-node discrepancy are exactly
those of VisitGaussianLocalMismatch.local_node; no fresh moment is used. -/
theorem actual (F:Frame p q L E) (hr:0<r) (hr1:r≤1) (x:E) (Y:Cube p→Ω→E)
    (μ:Measure Ω) (e:ℝ) (he:0≤e)
    (md:∀i,MemLp (fun z:Ω=>F.localSolve r hr hr1 x z.1 z.2 i-Y i z) 2 μ)
    (mq:∀i,MemLp (qdelta F hr hr1 x Y i) 2 μ) (mr:∀i,MemLp (nodeError (r:=r) F x Y i) 2 μ)
    (hres:∀i,rms μ (nodeError (r:=r) F x Y i)≤e):
    ∀i,rms μ (fun z:Ω=>F.localSolve r hr hr1 x z.1 z.2 i-Y i z)≤e/(1-(F.lip:ℝ)*F.localBound) ∧
      rms μ (qdelta F hr hr1 x Y i)≤(F.lip:ℝ)*(e/(1-(F.lip:ℝ)*F.localBound)):=by
  apply VisitGaussianNativeCenterTransfer.rows μ (localMatrix p q L r) F.lip F.localBound e he
    F.local_contract (F.local_row r hr hr1) _ _ _ md mq mr _ _ hres
  · intro i z
    conv_lhs => rw [F.localSolve_eq r hr hr1 x z.1 z.2 i]
    unfold nodeError qdelta ColdStartV13.LocalZeroGainBlock.actualForce
    simp_rw [smul_sub,Finset.sum_sub_distrib]
    abel
  · intro j z
    exact (F.local_force_lip hr hr1 j).norm_sub_le _ _
end
end ColdStartV13.VisitGaussianNativeLocalCenterTransfer

#print axioms ColdStartV13.VisitGaussianNativeLocalCenterTransfer.actual
