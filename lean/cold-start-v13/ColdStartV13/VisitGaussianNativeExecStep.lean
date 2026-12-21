import ColdStartV13.VisitGaussianNativeComparisonStep

namespace ColdStartV13.VisitGaussianV0704Step13NativeError
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeCompareNode
open ColdStartV13.VisitGaussianPhysicalBranch ColdStartV13.VisitGaussianOffTreeSolve
open ColdStartV13.VisitGaussianOffTreeEndG
open WithLp Finset
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

def execRef (C : Data d) (g : Vec d→Vec d) (n : Noise C.p d) (k : ℕ)
    (e : Config C.p d) (a : Addr C.p) : VisitController.Result d :=
  ((referCfg e a).map (VisitController.visit C.q C.L g n k)).getD (bad d)

def execShift (C : Data d) (g : Vec d→Vec d) (n : Noise C.p d) (k : ℕ)
    (e : Config C.p d) : Vec d :=
  let R := VisitScales.R C.q (e.row.radius*e.row.speed)
  let v := ForceTree.noiseVariance (outputWeight C.p) k
  accumulate ((activeRefs e.row).map (fun a=>(a.2,execRef C g n k e a.1))) +
    (e.row.radius*Real.sqrt ((VisitShift.endpoint R)^2-v*shiftNorm e.scope e.row^2)) • n e.path .shift

def execOut (C : Data d) (g : Vec d→Vec d) (n : Noise C.p d) (k : ℕ)
    (e : Config C.p d) (i : Clock C.p) : Config C.p d :=
  outputCfg e (gridRows C.q C.L e (execShift C g n k e) (readGain n e)) i

def cmpOut (C : Data d) (B : ClockBank d) (n : Noise C.p d) (k : ℕ)
    (s : State C.p d) (h : Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed)
    (i : Clock C.p) : State C.p d :=
  advance C s h (step C B n k s) i

theorem child_layout (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    (k : ℕ) (e : Config C.p d) (s : State C.p d) (hl : layout e=layout s.cfg)
    (h : Valid C s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed) (i : Clock C.p) :
    layout (execOut C g n k e i)=layout (cmpOut C B n k s h i).cfg :=
  VisitGaussianOffTreeLayout.output C.q C.L hl (execShift C g n k e) (readGain n e)
    (fun j=>(step C B n k s).S j) (fun j=>(step C B n k s).G j) i

end
end ColdStartV13.VisitGaussianV0704Step13NativeError
#print axioms ColdStartV13.VisitGaussianV0704Step13NativeError.child_layout
