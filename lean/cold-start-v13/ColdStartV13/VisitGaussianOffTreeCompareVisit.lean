import ColdStartV13.VisitGaussianOffTreeCompareNode
import ColdStartV13.VisitGaussianOffTreeLayout

namespace ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid
open ColdStartV13.VisitController ColdStartV13.VisitGaussianOffTreeSolve
open ColdStartV13.VisitGaussianOffTreeCompareNode
open Finset WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E × E

/-- The original stored formal row, extended with the already solved
forces of just the tables in scope. Addresses are still native. -/
structure State (p d : ℕ) where
  cfg : Config p d
  forces : Addr p → V (Fin d)

def readCorrection {p : ℕ} (s : State p d) : E :=
  ((s.cfg.row.refs.map fun a => a.2 • s.forces a.1).sum)

def center {p : ℕ} (s : State p d) : E :=
  toLp 2 s.cfg.row.center + readCorrection s

def reference {p : ℕ} (s : State p d) (a : Addr p) : Option (State p d) :=
  (referCfg s.cfg a).map (fun c=>{s with cfg:=c})

def appendForces {p : ℕ} (s : State p d) (Q : Cube p→E) (a : Addr p) : E :=
  if a.1 = s.cfg.scope.length then
    a.2.elim (fun _=>0) Q
  else s.forces a

def output {p : ℕ} (s : State p d) (table : Cube p→Stored p d)
    (Q : Cube p→E) (i : Clock p) : State p d :=
  ⟨outputCfg s.cfg table i,appendForces s Q⟩

def radiusRatio (C : Data d) (s : State C.p d) :=
  VisitScales.R C.q (s.cfg.row.radius*s.cfg.row.speed)

def rawShift (C : Data d) (s : State C.p d) (k : ℕ)
    (refs : E) (N : E) : E :=
  let ω := VisitShift.endpoint (radiusRatio C s)
  let v := ForceTree.noiseVariance (outputWeight C.p) k
  refs + (s.cfg.row.radius * Real.sqrt (ω^2-v*shiftNorm s.cfg.scope s.cfg.row^2)) • N

def normalizedW (C : Data d) (s : State C.p d) (S : E) : E :=
  (s.cfg.row.radius * VisitShift.endpoint (radiusRatio C s))⁻¹ • (S-readCorrection s)

structure Result (p d : ℕ) where
  ret : V (Fin d)
  leaf : Option (V (Fin d))
  marks : List (List (Edge p) × V (Fin d))

/-- One deterministic family of genuine exact spare clocks, selected
at fixed geometric parameters, before any private primitive is read.
The intended caller chooses from the previously priced native endpoint
theorem at each valid geometry (no dependency on realized state). -/
abbrev ClockBank (d : ℕ) := ℝ → ℝ → ℝ → V (Fin d) → ℝ →
  V (Fin d) × V (Fin d) → V (Fin d) × V (Fin d)

open Classical in
/-- The coupled comparison traversal. References precede the current
clock and outputs follow the numerical solve. Both branches read the
same original finite noise addresses. The default on invalid geometry
is never taken by valid native schedules; making it explicit keeps the
recursion structural on the true number of remaining visits. -/
def visit (C : Data d) (B : ClockBank d) (noise : Noise C.p d) :
    ℕ → State C.p d → Result C.p d
  | 0,s =>
    if s.cfg.task = .decode then ⟨0,some (center s),[]⟩
    else ⟨C.frame.force s.cfg.row.radius (center s),none,[]⟩
  | k+1,s =>
    let G := toLp 2 (readGain noise s.cfg)
    let N := toLp 2 (noise s.cfg.path .shift)
    let r := s.cfg.row.radius
    let δ := s.cfg.row.speed
    let R := radiusRatio C s
    if h : Valid C r R δ then
      let x := center s
      let ref := fun a : Addr C.p => ((reference s a).map (visit C B noise k)).getD ⟨0,none,[]⟩
      let refs := activeRefs s.cfg.row
      let S := rawShift C s k ((refs.map (fun a=>a.2 • (ref a.1).ret)).sum) N
      let W := normalizedW C s S
      let z := (W,G)
      let Q := forceFit C h x z
      let T := gridRows C.q C.L s.cfg (fun i=>S i) (fun i=>G i)
      let child := fun i=>visit C B noise k (output s T Q i)
      let rmarks := refs.flatMap (fun a=>(ref a.1).marks)
      if s.cfg.task = .decode then
        let a := child 0
        ⟨a.ret,a.leaf,rmarks++a.marks⟩
      else
        let cm := (List.finRange ((2^C.p)^2+1)).flatMap (fun i=>(child i).marks)
        let vals := fun i=>(child i).ret
        let ret := if s.cfg.task = .auxiliary then run C h (B r R δ) x z vals
                   else ∑ i,outputWeight C.p i • vals i
        ⟨ret,none,rmarks++(if s.cfg.task=.physical then [(s.cfg.path,W)] else [])++cm⟩
    else ⟨0,none,[]⟩

end
end ColdStartV13.VisitGaussianOffTreeCompareVisit
#print axioms ColdStartV13.VisitGaussianOffTreeCompareVisit.visit
