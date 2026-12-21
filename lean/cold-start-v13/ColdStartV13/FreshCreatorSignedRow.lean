import ColdStartV13.FreshCubeResidual
import ColdStartV13.VisitCreatorRMS

/-! Actual signed implicit-row tape evaluation, in the source creator
rather than an arbitrary comparison data structure. -/
namespace ColdStartV13.FreshCreatorSignedRow
open ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid ColdStartV13.VisitScales
open ColdStartV13.VisitController ColdStartV13.VisitCreatorRMS
open ColdStartV13.VisitCoupledDiscrepancy ColdStartV13.VisitStorageBridge
open ColdStartV13.FreshCubeResidual
open scoped BigOperators
noncomputable section

variable {Ω : Type*} {p d n : ℕ} {q L : ℝ}

private theorem all_cube_vector (f : Cube p → Vec d) :
    ((allCube p).map f).sum = ∑ j, f j := by
  ext k
  rw [Finset.sum_apply]
  have h : (((allCube p).map f).sum) k = ((allCube p).map (fun j => f j k)).sum := by
    let ev : Vec d →+ ℝ := Pi.evalAddMonoidHom (fun _ : Fin d => ℝ) k
    have hh := map_list_sum ev ((allCube p).map f)
    have he (y : Vec d) : ev y = y k := rfl
    simpa only [he,List.map_map,Function.comp_def] using hh
  rw [h,allCube_sum]

/-- The implementation's creator row reads its genuine normalized
shift from the signed older references and its own gain from the tape.
Its signed new references are exactly the sum with coefficient p. -/
theorem comparison_center_signed (D : Creator (Ω:=Ω) p d q L n)
    (ω : Ω) (i : Cube p) :
    let ρ := R q (D.radius*D.speed)
    let W := shiftStandardization q (D.noise ω) n (D.cfg ω) (D.idealRef ω) (D.Q ω)
    let G := readGain (D.noise ω) (D.cfg ω)
    WithLp.toLp 2 (localComparisonCenter q L (D.cfg ω) (D.x ω) W G (D.Qnext ω) i) =
      rowRight p D.radius ρ L (WithLp.toLp 2 (D.x ω)) (WithLp.toLp 2 W) (WithLp.toLp 2 G) i
      +(∑ j, coefficient p D.radius D.speed ρ L i j • WithLp.toLp 2 (D.Qnext ω j)) := by
  intro ρ W G
  unfold localComparisonCenter localNewCorrection
  rw [all_cube_vector,D.radius_eq,D.speed_eq]
  simp only [WithLp.toLp_add,WithLp.toLp_smul,WithLp.toLp_sum,rowRight,ρ]

end
end ColdStartV13.FreshCreatorSignedRow

#print axioms ColdStartV13.FreshCreatorSignedRow.comparison_center_signed
