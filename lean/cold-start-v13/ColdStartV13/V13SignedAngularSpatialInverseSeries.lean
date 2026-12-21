import ColdStartV13.ImplicitRowTaylor
import Mathlib.Analysis.Analytic.Constructions
open Set Filter Finset
open scoped Topology
open ColdStartV13.ImplicitRowTaylor
namespace ColdStartV13.SignedAngularSpatialInverseSeries
noncomputable section
universe u
variable {W A:Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [HasSummableGeomSeries A]

/-- Exact normalized spatial jets of the inverse at identity are
symmetrized sums of ordered products on the relevant compositions.
The order of the matrices is retained. -/
theorem neumann_jet (F:W→A) (x:W) (hf:AnalyticAt ℝ F x) (hzero:F x=0)
    (n:ℕ) (v:Fin n→W):
    jet (fun y=>Ring.inverse (1-F y)) x n v =
      (n.factorial:ℝ)⁻¹ • ∑σ:Equiv.Perm (Fin n),∑c:Composition n,
        (List.ofFn ((jet F x).applyComposition c (v ∘ σ))).prod :=by
  let g:=fun y:A=>Ring.inverse (1-y)
  have hG:HasFPowerSeriesAt g (formalMultilinearSeries_geometric ℝ A) (F x):=by
    rw [hzero]
    exact ⟨1,hasFPowerSeriesOnBall_inverse_one_sub ℝ A⟩
  have h:=hG.comp (hasFPowerSeriesAt_jet hf)
  change jet (g ∘ F) x n v = _
  simp only [jet,iteratedFDeriv_eq_perm_sum h,smul_apply,_root_.sum_apply,
    ContinuousMultilinearMap.domDomCongr_apply,FormalMultilinearSeries.comp,
    FormalMultilinearSeries.compAlongComposition_apply,
    formalMultilinearSeries_geometric,ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  rfl

omit [NormedSpace ℝ W] [NormedAlgebra ℝ A] [CompleteSpace A] in
/-- At a physical invertible chart, recenter around its actual
inverse. This moves the order-zero coefficient outside the
noncommutative Neumann series without changing coefficient values. -/
theorem recenter_inverse (D:W→A) (x:W) (hD:ContinuousAt D x) (u:Aˣ) (hu:D x=u):
    let T:=fun y=>(1:A)-(↑u⁻¹:A)*D y
    (fun y=>Ring.inverse (D y))=ᶠ[𝓝 x](fun y=>Ring.inverse (1-T y)*(↑u⁻¹:A)):=by
  intro T
  have hU:∀ᶠ y in 𝓝 x,IsUnit (D y):=hD.eventually (Units.isOpen.mem_nhds (show IsUnit (D x) from hu.symm ▸ u.isUnit))
  filter_upwards [hU] with y hy
  obtain ⟨v,hv⟩:=hy
  dsimp [T]
  rw [sub_sub_cancel,←hv,←Units.val_mul,Ring.inverse_unit,Ring.inverse_unit,←Units.val_mul]
  exact congrArg Units.val (by group)

end
end ColdStartV13.SignedAngularSpatialInverseSeries
#print axioms ColdStartV13.SignedAngularSpatialInverseSeries.neumann_jet
#print axioms ColdStartV13.SignedAngularSpatialInverseSeries.recenter_inverse

