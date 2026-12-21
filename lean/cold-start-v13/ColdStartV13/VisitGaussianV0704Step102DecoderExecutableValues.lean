import ColdStartV13.VisitGaussianOffTreeHistoryOutputCore
import ColdStartV13.VisitGaussianOffTreeHistoryOutputAppend
import ColdStartV13.VisitGaussianOffTreeReferenceIH

namespace ColdStartV13.VisitGaussianV0704Step102DecoderExecutableValues
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit (State)
open ColdStartV13.VisitGaussianOffTreeHistoryState ColdStartV13.VisitGaussianOffTreeHistoryOutput
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianOffTreeLayout
open MeasureTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

/-- Measured output geometry of the real executable table, with empty
force bookkeeping. In particular it depends on the revealed parent
shift and gain and no child read. -/
theorem output {H : Type*} [MeasurableSpace H] {C : Data d}
    {b k : ℕ} {cfg : Config C.p d} {s : H→State C.p d}
    (T : Family C b (k+1) cfg s) (S G : H→E) (hS : Measurable S) (hG : Measurable G)
    (i : Clock C.p) :
    let f := fun h=>gridRows C.q C.L (s h).cfg (fun j=>S h j) (fun j=>G h j)
    let next := fun h=>({cfg:=outputCfg (s h).cfg (f h) i,forces:=fun _=>0} : State C.p d)
    Family C (b+1) k (outputCfg cfg (gridRows C.q C.L cfg 0 0) i) next := by
  intro f next
  have hf (j : Cube C.p) : Measurable (fun h=>toLp 2 (f h j).center : H→E) := grid_center T S G hS hG j
  refine ⟨VisitGaussianOffTreeLive.output C T.ready 0 0 i,
    fun h=>VisitGaussianOffTreeLive.output C (T.live h) (fun j=>S h j) (fun j=>G h j) i,
    fun h=>VisitGaussianOffTreeLayout.output _ _ (T.layout h) (fun j=>S h j) (fun j=>G h j) 0 0 i,
    hf (outIndex i),measured_loaded T f hf i,fun _=>measurable_const⟩

private theorem accumulate_eq (l : List (ℝ×Result d)) :
    accumulate l=(l.map fun z=>z.1 • z.2.value).sum := by
  have H (a : Vec d) : l.foldl (fun v z=>v+z.1 • z.2.value) a=a+(l.map fun z=>z.1 • z.2.value).sum := by
    induction l generalizing a with
    | nil => simp only [List.foldl_nil,List.map_nil,List.sum_nil,add_zero]
    | cons x l ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]
  simpa only [accumulate,zero_add] using H 0

/-- The exact weighted vector return `accumulate` is a measured
function of the fixed finite list of native return evaluators. -/
theorem accumulate_measurable {H I : Type*} [MeasurableSpace H]
    (l : List I) (w : I→ℝ) (value : I→H→Result d)
    (hv : ∀ j∈l,Measurable (fun h=>toLp 2 (value j h).value : H→E)) :
    Measurable (fun h=>toLp 2 (accumulate (l.map fun j=>(w j,value j h))) : H→E) := by
  induction l with
  | nil =>
    simp only [List.map_nil]
    exact measurable_const
  | cons j l ih =>
    have hj := hv j (List.mem_cons_self)
    have htail := ih (fun j hj=>hv j (List.mem_cons_of_mem _ hj))
    have he : (fun h=>toLp 2 (accumulate ((j::l).map fun j=>(w j,value j h))) : H→E) =
        fun h=>w j • toLp 2 (value j h).value+toLp 2 (accumulate (l.map fun j=>(w j,value j h))) := by
      funext h
      simp only [accumulate_eq,List.map_cons,List.sum_cons,WithLp.toLp_add,WithLp.toLp_smul]
    rw [he]
    exact (hj.const_smul (w j)).add htail

end
end ColdStartV13.VisitGaussianV0704Step102DecoderExecutableValues
#print axioms ColdStartV13.VisitGaussianV0704Step102DecoderExecutableValues.output
#print axioms ColdStartV13.VisitGaussianV0704Step102DecoderExecutableValues.accumulate_measurable
