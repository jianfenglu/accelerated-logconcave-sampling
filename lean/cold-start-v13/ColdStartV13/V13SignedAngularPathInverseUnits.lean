import ColdStartV13.V13SignedAngularAffineInverse
import Mathlib.Topology.ContinuousMap.Compact
open Set Filter
open scoped Topology
open ColdStartV13.SignedAngularAffineInverse
namespace ColdStartV13.SignedAngularPathInverseUnits
noncomputable section
variable {Ω E X:Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "R"=>E→L[ℝ]E
local notation "Tape"=>C(Ω,R)

/-- If every actual time slice is invertible, their inverses form
one continuous path. The inverse is a Banach-algebra inverse in
the same time tape, not a pointwise selection after integration. -/
def inverseTape (D:Tape) (h:∀u,(D u).IsInvertible) : Tape :=
  ⟨fun u=>(D u).inverse,continuous_iff_continuousAt.mpr fun u=>
    (((h u).contDiffAt_map_inverse (n:=0)).continuousAt.comp (D.continuous.continuousAt))⟩

/-- Physical pointwise inverse implies a bona fide unit in the path
algebra, allowing arbitrary finite angular/spatial derivatives. -/
def tapeUnit (D:Tape) (h:∀u,(D u).IsInvertible) : Tapeˣ where
  val:=D
  inv:=inverseTape D h
  val_inv:=by
    ext1 u
    change (D u).comp ((D u).inverse)=ContinuousLinearMap.id ℝ E
    exact (h u).self_comp_inverse
  inv_val:=by
    ext1 u
    change ((D u).inverse).comp (D u)=ContinuousLinearMap.id ℝ E
    exact (h u).inverse_comp_self

omit [CompactSpace Ω] in
theorem tape_inverse_eq (D:Tape) (h:∀u,(D u).IsInvertible):
    Ring.inverse D=inverseTape D h:=by
  change Ring.inverse ((tapeUnit D h:Tape))=(↑(tapeUnit D h)⁻¹:Tape)
  exact Ring.inverse_unit _

/-- The joint parameter derivative may be carried out in
continuous-path norm, with a single compact-time inverse. -/
theorem actual_inverse_tape_contDiffAt (D:X→Tape) (x:X) (n:ℕ)
    (hD:ContDiffAt ℝ n D x) (hi:∀u,((D x) u).IsInvertible):
    ContDiffAt ℝ n (fun p=>Ring.inverse (D p)) x:=by
  let U:=tapeUnit (D x) hi
  have hI:ContDiffAt ℝ n (Ring.inverse:Tape→Tape) (D x):=
    by
      change ContDiffAt ℝ n (Ring.inverse:Tape→Tape) (↑U:Tape)
      exact (analyticAt_inverse (𝕜:=ℝ) (A:=C(Ω,E→L[ℝ]E)) U).contDiffAt
  exact hI.comp x hD

omit [NormedSpace ℝ X] in
theorem tape_inverse_eventually (D:X→Tape) (x:X) (hD:ContinuousAt D x)
    (hi:∀u,((D x) u).IsInvertible):
    ∀ᶠ p in 𝓝 x,∀u,(Ring.inverse (D p)) u=((D p) u).inverse:=by
  let U:=tapeUnit (D x) hi
  have hmem:{y:Tape | IsUnit y} ∈ 𝓝 (D x):=
    (@Units.isOpen C(Ω,E→L[ℝ]E) _ _ : IsOpen {y:Tape | IsUnit y}).mem_nhds (show (D x) ∈ {y:Tape | IsUnit y} from U.isUnit)
  have hUnit:∀ᶠ p in 𝓝 x,IsUnit (D p):=hD.eventually hmem
  filter_upwards [hUnit] with p hu
  obtain ⟨v,hv⟩:=hu
  intro u
  rw [←hv,Ring.inverse_unit]
  let L:R:=(v:Tape) u
  let K:R:=(↑v⁻¹:Tape) u
  have hLK:L.comp K=ContinuousLinearMap.id ℝ E:=congrArg (fun P:Tape=>P u) v.val_inv
  have hKL:K.comp L=ContinuousLinearMap.id ℝ E:=congrArg (fun P:Tape=>P u) v.inv_val
  let e : E ≃L[ℝ] E :=
    { toLinearEquiv :=
        { toLinearMap := L.toLinearMap,
          invFun := K,
          left_inv := fun w=>congrArg (fun M:R=>M w) hKL,
          right_inv := fun w=>congrArg (fun M:R=>M w) hLK },
      continuous_toFun := L.continuous,
      continuous_invFun := K.continuous }
  change K=L.inverse
  change e.symm.toContinuousLinearMap=e.toContinuousLinearMap.inverse
  exact (ContinuousLinearMap.inverse_equiv e).symm
end
end ColdStartV13.SignedAngularPathInverseUnits
#print axioms ColdStartV13.SignedAngularPathInverseUnits.actual_inverse_tape_contDiffAt
#print axioms ColdStartV13.SignedAngularPathInverseUnits.tape_inverse_eventually

