import ColdStartV13.VisitGaussianNativeExecStep
import ColdStartV13.VisitGaussianNativeCreatorStamp
import ColdStartV13.VisitGaussianOffTreeStoredForces

namespace ColdStartV13.VisitGaussianV0704Step16PairedTree
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeCompareRoot
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeStoredForces ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianV0704Step13NativeError WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "Stamp" => VisitGaussianNativeCreatorStamp.State

/-- Actual corresponding call configurations, at distinct native
physical or auxiliary positions. The two numerical centers need not
agree. The proof-only stamp carries the original creator ancestry. -/
structure Paired (C : Data d) (b k : ℕ) where
  exec : Config C.p d
  cmp : State C.p d
  stamp : Stamp C.p d
  hExec : Ready C b k exec
  hCmp : Ready C b k cmp.cfg
  hLayout : layout exec=layout cmp.cfg
  hStamp : stamp.cfg=cmp.cfg
  stored : Consistent C cmp

def root (C : Data d) (X Z : E) (task : Task) (i : Clock C.p) :
    Paired C 0 (C.k/2-1) :=
  ⟨initialCfg task (ofLp X) (ofLp Z) i,initial C task X Z i,
    VisitGaussianNativeCreatorStamp.root task (ofLp X) (ofLp Z) i,
    VisitGaussianOffTreeLive.root C task _ _ i,VisitGaussianOffTreeLive.root C task _ _ i,
    rfl,rfl,VisitGaussianOffTreeStoredForces.root C task X Z i⟩

/-- Output receives the exact independent numerical tables of the
executed and comparison branches, synchronized only on addresses,
native scales and elementary inputs. -/
def output (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d)
    {b k : ℕ} (s : Paired C b (k+1)) (i : Clock C.p) : Paired C (b+1) k :=
  let hv := VisitGaussianOffTreeLive.valid C s.hCmp
  let u := step C B n k s.cmp
  { exec := execOut C g n k s.exec i
    cmp := cmpOut C B n k s.cmp hv i
    stamp := VisitGaussianNativeCreatorStamp.output C.q C.L s.stamp (ofLp u.S) (ofLp u.G) i
    hExec := VisitGaussianOffTreeLive.output C s.hExec (execShift C g n k s.exec) (readGain n s.exec) i
    hCmp := VisitGaussianOffTreeLive.output C s.hCmp (ofLp u.S) (ofLp u.G) i
    hLayout := child_layout C B g n k s.exec s.cmp s.hLayout hv i
    hStamp := by rw [VisitGaussianNativeCreatorStamp.output_cfg,s.hStamp];rfl
    stored := VisitGaussianOffTreeStoredForces.output C s.cmp (shapes C s.hCmp.1).1 s.stored hv u.S u.G i }

private theorem has_ref {p : ℕ} {cfg : Config p d} (h : Good cfg) (a : Addr p) (c : ℝ)
    (ha : (a,c)∈activeRefs cfg.row) : ∃ r,cfg.scope.getRow a=some r := by
  have he:=h.1.1 (a,c) (List.mem_of_mem_filter ha)
  cases hr : cfg.scope.getRow a with
  | none => simp [hr] at he
  | some r => exact ⟨r,rfl⟩

theorem reference_pair (C : Data d) {b k : ℕ} (s : Paired C b (k+1))
    (a : Addr C.p) (c : ℝ) (ha : (a,c)∈activeRefs s.exec.row) :
    ∃ p : Paired C (b+1) k,referCfg s.exec a=some p.exec ∧
      VisitGaussianOffTreeCompareVisit.reference s.cmp a=some p.cmp ∧
      VisitGaussianNativeCreatorStamp.reference s.stamp a=some p.stamp := by
  have hR : (a,c)∈activeRefs s.cmp.cfg.row := VisitGaussianOffTreeLayout.active s.hLayout ▸ ha
  obtain ⟨r,hr⟩:=has_ref (shapes C s.hExec.1).1 a c ha
  obtain ⟨r',hr'⟩:=has_ref (shapes C s.hCmp.1).1 a c hR
  let e' : Config C.p d := {s.exec with row:=r,path:=.reference a::s.exec.path,task:=.auxiliary}
  let c' : State C.p d := {s.cmp with cfg:={s.cmp.cfg with row:=r',path:=.reference a::s.cmp.cfg.path,task:=.auxiliary}}
  have hLen : s.stamp.rows.length=c'.cfg.scope.length := calc
    _ = s.stamp.cfg.scope.length := s.stamp.size
    _ = s.cmp.cfg.scope.length := congrArg (fun c : Config C.p d=>c.scope.length) s.hStamp
    _ = c'.cfg.scope.length := rfl
  let t' : Stamp C.p d := ⟨c'.cfg,s.stamp.rows,s.stamp.rows[a.1]?.getD none,hLen⟩
  have he : referCfg s.exec a=some e' := by simp only [referCfg,e',hr,Option.map_some]
  have hc : referCfg s.cmp.cfg a=some c'.cfg := by simp only [referCfg,c',hr',Option.map_some]
  have hcc : VisitGaussianOffTreeCompareVisit.reference s.cmp a=some c' := by
    simp only [VisitGaussianOffTreeCompareVisit.reference,hc,Option.map_some,c']
  have hy : layout e'=layout c'.cfg := by
    have h := VisitGaussianOffTreeLayout.reference s.hLayout a
    rw [he,hc,Option.map_some,Option.map_some] at h
    exact Option.some.inj h
  let p : Paired C (b+1) k :=
    ⟨e',c',t',VisitGaussianOffTreeLive.reference C s.hExec a he,
      VisitGaussianOffTreeLive.reference C s.hCmp a hc,hy,rfl,
      VisitGaussianOffTreeStoredForces.reference_consistent C s.stored a hcc⟩
  refine ⟨p,he,hcc,?_⟩
  unfold VisitGaussianNativeCreatorStamp.reference
  simp only [s.hStamp,hr',Option.map_some,p,t',c']

/-- The genuine pair selected by the native reference address, no
negative/error default. -/
def reference (C : Data d) {b k : ℕ} (s : Paired C b (k+1))
    (a : {r : Addr C.p×ℝ // r∈activeRefs s.exec.row}) : Paired C (b+1) k :=
  Classical.choose (reference_pair C s a.val.1 a.val.2 a.property)

theorem reference_fields (C : Data d) {b k : ℕ} (s : Paired C b (k+1))
    (a : {r : Addr C.p×ℝ // r∈activeRefs s.exec.row}) :
    referCfg s.exec a.val.1=some (reference C s a).exec ∧
    VisitGaussianOffTreeCompareVisit.reference s.cmp a.val.1=some (reference C s a).cmp ∧
    VisitGaussianNativeCreatorStamp.reference s.stamp a.val.1=some (reference C s a).stamp :=
  Classical.choose_spec (reference_pair C s a.val.1 a.val.2 a.property)

/-- The complete finite paired trace, including terminal rows. Both
ranks and actual creator stamps survive arbitrary original references. -/
def trace (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (n : Noise C.p d) :
    (k b : ℕ)→Paired C b k→List (Σ k b : ℕ,Paired C b k)
  | 0,b,s => [⟨0,b,s⟩]
  | k+1,b,s => ⟨k+1,b,s⟩::
    (activeRefs s.exec.row).attach.flatMap (fun a=>trace C B g n k (b+1) (reference C s a)) ++
    (VisitNoisePathTrace.outputClocks C.p s.exec.task).flatMap
      (fun i=>trace C B g n k (b+1) (output C B g n s i))

end
end ColdStartV13.VisitGaussianV0704Step16PairedTree
#print axioms ColdStartV13.VisitGaussianV0704Step16PairedTree.reference_fields
#print axioms ColdStartV13.VisitGaussianV0704Step16PairedTree.trace
