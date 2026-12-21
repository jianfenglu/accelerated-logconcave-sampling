import ColdStartV13.V0903TimeWindow
import ColdStartV13.VisitArrayConditioning
import Mathlib.MeasureTheory.Measure.Prod

namespace ColdStartV13.V0903TimePhysicalDrop
open Real Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open scoped Topology
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "Bank" => ArraySpace m d
local notation "S" => X×Bank
local notation "M" => Measure.prod (volume : Measure X) (volume : Measure Bank)
local notation "Tape" => (S×X)×X

/-- Reorder, do not resample: these permutations drop precisely the old
array in (Y,N,O) and the entire old state in (x,O). -/
def keep : Tape≃ₗᵢ[ℝ]((X×X)×X)×Bank where
  toFun w:=(((w.1.1.1,w.1.2),w.2),w.1.1.2)
  invFun w:=(((w.1.1.1,w.2),w.1.1.2),w.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' w := by simp [Prod.norm_def,max_assoc,max_comm,max_left_comm]

def projected : Tape≃ₗᵢ[ℝ](X×X)×S :=
  (LinearIsometryEquiv.prodAssoc ℝ S X X).trans (LinearIsometryEquiv.prodComm ℝ S (X×X))

theorem projected_law :
    MeasurePreserving (projected (m:=m) (d:=d)) (((M).prod volume).prod volume) ((volume.prod volume).prod M) := by
  let q := M
  let : SFinite q := inferInstanceAs (SFinite ((volume : Measure X).prod (volume : Measure Bank)))
  exact (measurePreserving_swap (μ:=q) (ν:=((volume : Measure X).prod volume))).comp
    (measurePreserving_prodAssoc q (volume : Measure X) volume)

theorem keep_law :
    MeasurePreserving (keep (m:=m) (d:=d)) (((M).prod volume).prod volume) (((volume.prod volume).prod volume).prod volume) := by
  let n := (volume : Measure X)
  let q := (volume : Measure Bank)
  let R := (n.prod n)
  let P := (measurePreserving_prodAssoc n q R).comp (measurePreserving_prodAssoc (n.prod q) n n)
  let Q := (MeasurePreserving.id n).prod (measurePreserving_swap (μ:=q) (ν:=R))
  let H := (measurePreserving_prodAssoc n R q).symm.comp (Q.comp P)
  exact ((measurePreserving_prodAssoc n n n).symm.prod (MeasurePreserving.id q)).comp H

end
end ColdStartV13.V0903TimePhysicalDrop
#print axioms ColdStartV13.V0903TimePhysicalDrop.keep_law
