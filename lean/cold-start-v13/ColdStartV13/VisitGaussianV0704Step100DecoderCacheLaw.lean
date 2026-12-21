import ColdStartV13.VisitGaussianV0704Step99DecoderCacheGeometry
import ColdStartV13.VisitGaussianOffTreeNativeCylinder

open private ColdStartV13.VisitGaussianOffTreeNativeCylinder.vector_rows
  from ColdStartV13.VisitGaussianOffTreeNativeCylinder
namespace ColdStartV13.VisitGaussianV0704Step100DecoderCacheLaw
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitGaussianV0704Step99DecoderCacheGeometry (seedSlot seedSlot_injective)
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {p d n : ℕ}
local notation "E" => Space d
local notation "A" => ArraySpace (actualCount p (n+1)) d

def seed (z : A) (j : Option (Fin n)) : E := readBlock (seedSlot p n j) z

/-- Exact finite projection of the unconditioned virtual analysis array.
The none coordinate is the original scalar root; each some j is the
cached gain at the actual decoder node of depth j. Their product law
comes from distinct selected coordinates, not exchangeability applied
to computed comparison states. -/
theorem actual (hp : 1≤p) :
    MeasurePreserving (seed (p:=p) (d:=d) (n:=n)) (stdGaussian A)
      (Measure.pi (fun _ : Option (Fin n)=>stdGaussian E)) := by
  let B := Fin (actualCount p (n+1))×Fin d
  let Q := (Option (Fin n))×Fin d
  let tag := fun j : Q => (seedSlot p n j.1,j.2)
  have ht : Function.Injective tag := by
    intro i j h
    exact Prod.ext (seedSlot_injective hp n (congrArg Prod.fst h)) (congrArg (fun z : B=>z.2) h)
  let get := fun (w : B→ℝ) (j : Q) => w (tag j)
  let pack := fun (w : Q→ℝ) (j : Option (Fin n)) => (toLp 2 (fun i=>w (j,i)) : E)
  have hget : Measurable get := measurable_pi_iff.mpr (fun j=>measurable_pi_apply (tag j))
  have hpack : Measurable pack := by
    apply measurable_pi_iff.mpr
    intro j
    exact (by fun_prop : Measurable (toLp 2 : (Fin d→ℝ)→E)).comp
      (measurable_pi_iff.mpr fun i=>measurable_pi_apply (j,i))
  have hG : (Measure.pi (fun _ : B=>gaussianReal 0 1)).map get =
      Measure.pi (fun _ : Q=>gaussianReal 0 1) := by
    simpa only [get,Measure.infinitePi_eq_pi] using
      (Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ : B=>gaussianReal 0 1) ht)
  have hseed : Measurable (seed (p:=p) (d:=d) (n:=n)) :=
    measurable_pi_iff.mpr (fun j=>(readBlock (seedSlot p n j)).continuous.measurable)
  have hL : Measurable (toLp 2 : (B→ℝ)→A) := by fun_prop
  refine ⟨hseed,?_⟩
  rw [←map_pi_eq_stdGaussian,Measure.map_map hseed hL]
  change (Measure.pi (fun _ : B=>gaussianReal 0 1)).map (pack ∘ get)=_
  rw [←Measure.map_map hpack hget,hG,ColdStartV13.VisitGaussianOffTreeNativeCylinder.vector_rows]

end
end ColdStartV13.VisitGaussianV0704Step100DecoderCacheLaw
#print axioms ColdStartV13.VisitGaussianV0704Step100DecoderCacheLaw.actual
