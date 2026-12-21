import ColdStartV13.VisitGaussianV0704Step73PhysicalLeafOccurrence
import ColdStartV13.VisitDecoderArithmeticCore

namespace ColdStartV13.VisitGaussianV0704Step77DecoderZeroPath
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianV0704Step70LiteralLeafPrice (grad)
open ColdStartV13.VisitArrayConditioning WithLp
noncomputable section
variable {p d : ℕ}
local notation "E" => Space d

def physicalize (cfg : Config p d) : Config p d := {cfg with task:=.physical}

private theorem generated (q L : ℝ) (g : Vec d→Vec d) (n : Noise p d) (k : ℕ)
    (cfg : Config p d) (h : cfg.task=.decode) :
    generatedTable q L g n k cfg=generatedTable q L g n k (physicalize cfg) := by
  have hG : readGain n cfg=readGain n (physicalize cfg) := by
    simp only [readGain,h,physicalize,reduceCtorEq,ite_false,ite_true]
  unfold generatedTable
  rw [hG]
  rfl

def complete (q L : ℝ) (g : Vec d→Vec d) (n : Noise p d) :
    ℕ→Config p d→Config p d
  | 0,s=>s
  | k+1,s=>complete q L g n k (outputCfg s (generatedTable q L g n k s) 0)

/-- Decoder stopping and full comparison completion follow the same
stored formal rows along firstRoot and repeated output index 0.
Every auxiliary call still dispatches to the literal saved row and
uses its original elementary noise. -/
theorem read_complete (q L : ℝ) (g : Vec d→Vec d) (n : Noise p d)
    (k : ℕ) (cfg : Config p d) (h : cfg.task=.decode) :
    (visit q L g n k cfg).output=some (complete q L g n k (physicalize cfg)).row.center := by
  induction k generalizing cfg with
  | zero => exact (decoder_terminal q L g n cfg h).1
  | succ k ih =>
    rw [visit,ite_eq_left h]
    let s := outputCfg cfg (generatedTable q L g n k cfg) 0
    change (visit q L g n k s).output=_
    have hs : s.task=.decode := h
    have hP : physicalize s=outputCfg (physicalize cfg) (generatedTable q L g n k (physicalize cfg)) 0 := by
      unfold s
      rw [generated q L g n k cfg h]
      rfl
    rw [ih s hs,hP,complete]

private theorem same_path (C : Data d) (g : Vec d→Vec d) (n : Noise C.p d)
    (X Z : E) (i : Clock C.p) (k : ℕ) (l : List (Clock C.p))
    (h : k+l.length=C.k/2-1) :
    complete C.q C.L g n k (execAt C g n X Z i l)=
      execAt C g n X Z i (List.replicate k (0 : Clock C.p)++l) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have hk : k=C.k/2-(l.length+2) := by have := C.k16;omega
    rw [complete]
    have he : outputCfg (execAt C g n X Z i l)
        (generatedTable C.q C.L g n k (execAt C g n X Z i l)) 0=execAt C g n X Z i (0::l) := by
      rw [execAt,←hk]
    rw [he,ih (0::l) (by simp only [List.length_cons];omega)]
    congr 1
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]

theorem actual (C : Data d) (n : Noise C.p d) (X Z : E) :
    (decodeTraverse C.q C.L (C.k/2-1) (ofLp X) (ofLp Z) (grad C) n).output=
      some (execAt C (grad C) n X Z (firstRoot C.p) (List.replicate (C.k/2-1) (0:Clock C.p))).row.center := by
  let s := initialCfg .decode (ofLp X) (ofLp Z) (firstRoot C.p)
  change (visit C.q C.L (grad C) n (C.k/2-1) s).output=_
  rw [read_complete C.q C.L (grad C) n (C.k/2-1) s rfl]
  change some (complete C.q C.L (grad C) n (C.k/2-1)
    (execAt C (grad C) n X Z (firstRoot C.p) [])).row.center=_
  rw [same_path _ _ _ _ _ _ _ [] (by simp),List.append_nil]

end
end ColdStartV13.VisitGaussianV0704Step77DecoderZeroPath
#print axioms ColdStartV13.VisitGaussianV0704Step77DecoderZeroPath.read_complete
#print axioms ColdStartV13.VisitGaussianV0704Step77DecoderZeroPath.actual
