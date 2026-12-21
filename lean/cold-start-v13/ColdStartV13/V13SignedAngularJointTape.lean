import ColdStartV13.V13SignedAngularPathEvalJet
import ColdStartV13.V13SignedAngularPathInverseUnits
open Set Filter
open scoped Topology ContDiff
open ColdStartV13.ImplicitRowVolterra ColdStartV13.SignedAngularPathEvalJet ColdStartV13.SignedAngularPathInverseUnits
namespace ColdStartV13.SignedAngularJointTape
noncomputable section
universe u
variable {Z X:Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [CompleteSpace X]
local notation "Path"=>C(UnitInterval,X)
local notation "Op"=>X→L[ℝ]X
local notation "Tape"=>C(UnitInterval,Op)

/-- The actual path-valued partial derivative. Spatial slots remain
separate from the signed scheduling variable. -/
def spatialTape (F:Z×X→Path) (p:Z×X):Tape:=
  evalPathDerivative ((fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ Z X))

omit [CompleteSpace X] in
theorem spatialTape_eq (F:Z×X→Path) (p:Z×X) (hF:DifferentiableAt ℝ F p) (u:UnitInterval):
    spatialTape F p u=fderiv ℝ (fun q:X=>F (p.1,q) u) p.2:=by
  let L:=ContinuousLinearMap.inr ℝ Z X
  have hA:HasFDerivAt (fun x:X=>(p.1,x)) L p.2:=hasFDerivAt_prodMk_right p.1 p.2
  have hD:=hF.hasFDerivAt.comp p.2 hA
  let E:Path→L[ℝ]X:=ContinuousMap.evalCLM ℝ u
  exact (E.hasFDerivAt.comp p.2 hD).fderiv.symm

omit [CompleteSpace X] in
theorem spatialTape_contDiffAt (F:Z×X→Path) (p:Z×X) (n:ℕ) (hF:ContDiffAt ℝ (n+1:ℕ) F p):
    ContDiffAt ℝ n (spatialTape F) p:=by
  have hD:ContDiffAt ℝ n (fun q=>(fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Z X)) p:=
    (hF.fderiv_right (m:=n) (by exact_mod_cast (Nat.le_refl (n+1)))).clm_comp contDiffAt_const
  have hG:IsBoundedLinearMap ℝ (fun L:(X→L[ℝ]Path)=>evalPathDerivative L):=
    ⟨⟨fun L M=>evalPathDerivative.map_add L M,fun c L=>evalPathDerivative.map_smul c L⟩,
      ⟨1,zero_lt_one,evalPathDerivative_bound⟩⟩
  exact hG.contDiff.contDiffAt.comp p hD

/-- At an actual prefix family, all finite mixed derivatives of the
same inverse field can be taken in compact path norm. The eventual
equality makes this statement appropriate on the open admissible
signed-angle interval, without a fictitious global force extension. -/
theorem inverse_of_spatial_tape (F:Z×X→Path) (p:Z×X) (n:ℕ) (hF:ContDiffAt ℝ (n+1:ℕ) F p)
    (hI:∀u,(fderiv ℝ (fun q:X=>F (p.1,q) u) p.2).IsInvertible):
    let J:=fun q=>Ring.inverse (spatialTape F q)
    ContDiffAt ℝ n J p ∧
      ∀ᶠ q in 𝓝 p,∀u,J q u=(fderiv ℝ (fun x:X=>F (q.1,x) u) q.2).inverse:=by
  intro J
  have hD:=spatialTape_contDiffAt F p n hF
  have hD':∀u,((spatialTape F p) u).IsInvertible:=fun u=>by
    rw [spatialTape_eq F p (hF.differentiableAt (by norm_cast))]
    exact hI u
  refine ⟨actual_inverse_tape_contDiffAt _ _ _ hD hD',?_⟩
  have hOne:ContDiffAt ℝ 1 F p:=hF.of_le (by exact_mod_cast Nat.succ_pos n)
  filter_upwards [tape_inverse_eventually _ _ hD.continuousAt hD',hOne.eventually (by norm_num)] with q hq hd u
  rw [hq u,spatialTape_eq F q (hd.differentiableAt one_ne_zero)]
end
end ColdStartV13.SignedAngularJointTape
#print axioms ColdStartV13.SignedAngularJointTape.inverse_of_spatial_tape
