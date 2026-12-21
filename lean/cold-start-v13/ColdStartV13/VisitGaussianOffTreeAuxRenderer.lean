import ColdStartV13.VisitGaussianOffTreeCompareVisit
import ColdStartV13.VisitGaussianOffTreeLive
import ColdStartV13.VisitGaussianOffTreeReferenceMass
import ColdStartV13.VisitGaussianOffTreeReferenceLaw

namespace ColdStartV13.VisitGaussianOffTreeAuxRenderer
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianOffTreeSolve
open ColdStartV13.VisitGaussianOffTreeCompareNode
open MeasureTheory WithLp Finset
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

private theorem active_correction {p : ℕ} (cfg : Config p d) (Q : Addr p→E) :
    ((activeRefs cfg.row).map (fun a=>a.2 • Q a.1)).sum =
      (cfg.row.refs.map (fun a=>a.2 • Q a.1)).sum := by
  classical
  unfold activeRefs
  induction cfg.row.refs with
  | nil => rfl
  | cons a as ih =>
    simp only [decide_not] at ih
    by_cases h:a.2=0
    · simp [h,ih]
    · simp [h,ih]

private theorem sum_sub {F : Type*} (xs : List F) (f g : F→E) :
    (xs.map f).sum-(xs.map g).sum=(xs.map (fun z=>f z-g z)).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,←ih]
    abel

/-- Native normalized W is exactly the reference-only centered sum
plus its own elementary N, before applying any Gaussian law. The
center subtracted at a reference is its read from the actual stored
force table. -/
theorem normalized_eq (C : Data d) (s : State C.p d) (k : ℕ)
    (F : Addr C.p→E) (N : E) :
    normalizedW C s
      (rawShift C s k (((activeRefs s.cfg.row).map (fun a=>a.2 • F a.1)).sum) N) =
      VisitGaussianOffTreeReferenceLaw.shift
        (fun i : Ref s.cfg=>(rowAt s.cfg i).2) s.cfg.row.radius
        (VisitShift.endpoint (radiusRatio C s)) (ForceTree.noiseVariance (outputWeight C.p) k)
        (shiftNorm s.cfg.scope s.cfg.row) (fun i=>F (rowAt s.cfg i).1-s.forces (rowAt s.cfg i).1,N) := by
  unfold normalizedW rawShift readCorrection VisitGaussianOffTreeReferenceLaw.shift
  rw [←active_correction s.cfg]
  rw [add_sub_right_comm,sum_sub]
  simp only [←smul_sub,Fin.sum_univ_def,rowAt,List.get_eq_getElem]
  have hList := List.ofFn_getElem_eq_map (activeRefs s.cfg.row)
    (fun z : Addr C.p × ℝ => z.2 • (F z.1-s.forces z.1))
  rw [←List.ofFn_eq_map,hList]

/-- At terminal depth the actual comparison returns the stored
posterior force at the entering center, so the centered law is Dirac. -/
theorem aux_base (C : Data d) (B : ClockBank d) (n : Noise C.p d) (s : State C.p d)
    (ht : s.cfg.task=.auxiliary) :
    (visit C B n 0 s).ret-C.frame.force s.cfg.row.radius (center s)=0 := by
  have hd : s.cfg.task≠.decode := by rw [ht]; decide
  simp [VisitGaussianOffTreeCompareVisit.visit,hd]

set_option maxHeartbeats 250000 in
/-- Expose the native recursive successor on one comparison tape.
Reference subcalls are evaluated first; outputs receive the numerical
table from that same pair of inputs. This formula is what the
conditional AuxStep theorem consumes. -/
theorem aux_succ (C : Data d) (B : ClockBank d) (n : Noise C.p d)
    (s : State C.p d) {b k : ℕ}
    (hl : Ready C b (k+1) s.cfg) (task : s.cfg.task=.auxiliary) :
    let r := s.cfg.row.radius
    let δ := s.cfg.row.speed
    let R := radiusRatio C s
    let hv : Valid C r R δ := VisitGaussianOffTreeLive.valid C hl
    let ref := fun a : Addr C.p => ((reference s a).map (visit C B n k)).getD ⟨0,none,[]⟩
    let N : E := toLp 2 (n s.cfg.path .shift)
    let G : E := toLp 2 (n s.cfg.path .auxiliary)
    let F := fun a : Addr C.p=>(ref a).ret
    let S := rawShift C s k (((activeRefs s.cfg.row).map (fun a=>a.2 • F a.1)).sum) N
    let W := VisitGaussianOffTreeReferenceLaw.shift
      (fun j : Ref s.cfg=>(rowAt s.cfg j).2) r (VisitShift.endpoint R)
      (ForceTree.noiseVariance (outputWeight C.p) k) (shiftNorm s.cfg.scope s.cfg.row)
      (fun j=>F (rowAt s.cfg j).1-s.forces (rowAt s.cfg j).1,N)
    let T := gridRows C.q C.L s.cfg (fun i=>S i) (fun i=>G i)
    let x := center s
    let Q := forceFit C hv x (W,G)
    let Qr := fun i=>(visit C B n k (output s T Q i)).ret
    (visit C B n (k+1) s).ret-C.frame.force r x =
      run C hv (B r R δ) x (W,G) Qr-C.frame.force r x := by
  intro r δ R hv ref N G F S W T x Q Qr
  have hW : normalizedW C s S=W := normalized_eq C s k F N
  rw [show (visit C B n (k+1) s).ret =
      run C hv (B r R δ) x (W,G) Qr from by
    unfold VisitGaussianOffTreeCompareVisit.visit
    simp [hv,readGain,task,hW,ref,N,G,F,S,T,x,Q,Qr,r,δ,R]]
end
end ColdStartV13.VisitGaussianOffTreeAuxRenderer
#print axioms ColdStartV13.VisitGaussianOffTreeAuxRenderer.normalized_eq
#print axioms ColdStartV13.VisitGaussianOffTreeAuxRenderer.aux_succ
