import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-! Two elementary Borel transports used by the initial mixed score.
Both are independent of the choice of a parametric inverse. -/
namespace ColdStartV13.V0808MeasuredTransport
open Set MeasureTheory ContinuousLinearMap
noncomputable section
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "Op" => X→L[ℝ]X
local notation "P" => (ℝ×X)×X

/-- A jointly continuous family of bijections over the time/position base
has a jointly Borel inverse, with no differentiability in time needed. -/
theorem inverse (D : ℝ→X→X≃X) (hf : Continuous (fun a : P=>D a.1.1 a.1.2 a.2)) :
    Measurable (fun a : P=>(D a.1.1 a.1.2).symm a.2) := by
  let e : P≃P := {
    toFun := fun y=>(y.1,D y.1.1 y.1.2 y.2)
    invFun := fun y=>(y.1,(D y.1.1 y.1.2).symm y.2)
    left_inv := fun y=>Prod.ext rfl ((D y.1.1 y.1.2).symm_apply_apply y.2)
    right_inv := fun y=>Prod.ext rfl ((D y.1.1 y.1.2).apply_symm_apply y.2) }
  have he : Continuous e := continuous_fst.prodMk hf
  have emb := he.measurableEmbedding e.injective
  have hinv : Measurable e.symm := emb.measurable_comp_iff.mp (by
    rw [e.self_comp_symm]; exact measurable_id)
  exact measurable_snd.comp hinv

/-- On a finite real Euclidean space it suffices to check the operator on
the fixed orthonormal basis, even over an arbitrary measurable base. -/
theorem operator {T : Type*} [MeasurableSpace T] [MeasurableSpace Op] [BorelSpace Op]
    (f : T→Op) (h : ∀ i : Fin d,Measurable (fun t=>f t ((EuclideanSpace.basisFun (Fin d) ℝ) i))) :
    Measurable f := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let eval : Op→(Fin d→X) := fun A i=>A (b i)
  have hcont : Continuous eval := continuous_pi (fun i=>(ContinuousLinearMap.apply ℝ X (b i)).continuous)
  have hinj : Function.Injective eval := by
    intro A B hAB
    apply ContinuousLinearMap.ext
    intro x
    calc
      A x=A (∑ i,b.repr x i • b i) := congrArg A (b.sum_repr x).symm
      _=B (∑ i,b.repr x i • b i) := by
        simp only [map_sum,map_smul]
        exact Finset.sum_congr rfl (fun i _=>congrArg (fun y : X=>b.repr x i • y) (congrFun hAB i))
      _=B x := congrArg B (b.sum_repr x)
  exact (hcont.measurableEmbedding hinj).measurable_comp_iff.mp (measurable_pi_iff.mpr h)

#print axioms inverse
#print axioms operator
end
end ColdStartV13.V0808MeasuredTransport
