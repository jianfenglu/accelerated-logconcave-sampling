import ColdStartV13.VisitGaussianV0704Step31HistoryProduct
import ColdStartV13.VisitGaussianNativeComparisonStep
import ColdStartV13.VisitGaussianV0704Step08CacheRead

namespace ColdStartV13.VisitGaussianV0704Step32HistoryReplay
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeHistoryState
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeStoredForces
open ColdStartV13.VisitGaussianOffTreeAuxRequests ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianV0704Step03PhysicalPacket ColdStartV13.VisitGaussianV0704Step08CacheRead
open ColdStartV13.VisitGaussianV0704Step09Chronology (A)
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse ColdStartV13.VisitGaussianV0704Step29AncestorRequests
open ColdStartV13.VisitGaussianV0704Step31HistoryProduct
open ColdStartV13.VisitGaussianPhysicalBranch ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitProjectionCache
open MeasureTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

abbrev Hist (C : Data d) (past : List (Slot C.p)) :=
  A C×(Fin past.length→E)

open Classical in
def taped (C : Data d) (past : List (Slot C.p)) (u : Hist C past)
    (q : Slot C.p) : E :=
  if q.2=.physical then cachedGain q.1 u.1
  else if h:q∈past then u.2 (Classical.choose (List.mem_iff_get.mp h))
  else 0

def restored (C : Data d) (past : List (Slot C.p)) (u : Hist C past) : Noise C.p d :=
  fun p r=>ofLp (taped C past u (p,r))

theorem measured (C : Data d) (past : List (Slot C.p)) (a : Slot C.p) :
    Measurable (fun h : Hist C past=>taped C past h a) := by
  classical
  by_cases hp : a.2=.physical
  · have hRead : (fun h : Hist C past=>taped C past h a)=cachedGain a.1 ∘ Prod.fst := by
      funext h
      exact ite_eq_left hp
    rw [hRead]
    exact (gain_measurable (H:=C.k/2) (d:=d) a.1).comp measurable_fst
  · by_cases ha : a∈past
    · simp only [taped,hp,ite_false,dite_eq_left ha]
      exact (measurable_pi_apply _).comp measurable_snd
    · simpa only [taped,hp,ite_false,dite_eq_right ha] using
        (measurable_const : Measurable (fun _ : Hist C past=>(0:E)))

theorem physical (C : Data d) (P : E) (t : ℕ) (g₁ g₂ : ℝ)
    (past : List (Slot C.p)) (w : Realization d) (p : List (Edge C.p)) :
    restored C past (entry C P t g₁ g₂ past w) p .physical=CNoise C P t g₁ g₂ w p .physical := by
  simp only [restored,taped,entry,ite_true,cachedGain,WithLp.ofLp_toLp,CNoise,
    ColdStartV13.VisitGaussianV0704Step09Chronology.decorate,cacheNoise]

theorem revealed (C : Data d) (P : E) (t : ℕ) (g₁ g₂ : ℝ)
    (past : List (Slot C.p)) (w : Realization d) (a : Slot C.p) (ha : a∈past) :
    restored C past (entry C P t g₁ g₂ past w) a.1 a.2=CNoise C P t g₁ g₂ w a.1 a.2 := by
  classical
  rcases a with ⟨p,r⟩
  cases r with
  | physical => exact physical C P t g₁ g₂ past w p
  | auxiliary =>
    simp only [restored,taped,reduceCtorEq,ite_false,dite_eq_left ha,entry,
      Classical.choose_spec (List.mem_iff_get.mp ha),WithLp.ofLp_toLp,CNoise,
      ColdStartV13.VisitGaussianV0704Step09Chronology.decorate,cacheNoise]
  | shift =>
    simp only [restored,taped,reduceCtorEq,ite_false,dite_eq_left ha,entry,
      Classical.choose_spec (List.mem_iff_get.mp ha),WithLp.ofLp_toLp,CNoise,
      ColdStartV13.VisitGaussianV0704Step09Chronology.decorate,cacheNoise]

def before (C : Data d) (past extra : List (Slot C.p)) (h : Hist C (past++extra)) :
    Hist C past :=
  (h.1,fun i=>h.2 (i.castLE (by simp)))

theorem before_measurable (C : Data d) (past extra : List (Slot C.p)) :
    Measurable (before C past extra) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr
    (fun i=>(measurable_pi_apply (i.castLE (by simp))).comp measurable_snd))

theorem before_entry (C : Data d) (P : E) (t : ℕ) (g₁ g₂ : ℝ)
    (past extra : List (Slot C.p)) (w : Realization d) :
    before C past extra (entry C P t g₁ g₂ (past++extra) w)=entry C P t g₁ g₂ past w := by
  refine Prod.ext rfl ?_
  funext i
  have hg : (past++extra).get (i.castLE (by simp))=past.get i := by
    have hLt : i.val<(past++extra).length := i.isLt.trans_le (by simp)
    change (past++extra)[i.val]'hLt=past[i.val]'i.isLt
    exact List.getElem_append_left i.isLt
  simp only [before,entry,hg]

/-- Forward-measurability of the physical comparison's ancestor
renderer, for either local task, on an arbitrary *already exposed*
finite tape. The actual step uses only the finite reference packet. -/
theorem clock_measurable (C : Data d) (B : ClockBank d) (bank : GenuineBank C B)
    {past : List (Slot C.p)} {b k : ℕ} {cfg : Config C.p d}
    (s : Hist C past→State C.p d) (F : Family C b (k+1) cfg s)
    (stored : ∀h,Consistent C (s h)) :
    Measurable (fun h=>(step C B (restored C past h) k (s h)).W) ∧
      Measurable (fun h=>(step C B (restored C past h) k (s h)).G) := by
  obtain ⟨M,hM,_,hSame⟩:=VisitGaussianV0704Step03PhysicalPacket.actual C B bank s F stored
  have hp : Measurable (fun h=>readPacket C k cfg (restored C past h)) := by
    apply Measurable.prodMk
    · apply measurable_pi_iff.mpr
      intro j
      apply measurable_pi_iff.mpr
      intro a
      exact measured C past ((refList C k cfg j).get a)
    · exact measured C past (cfg.path,.shift)
  refine ⟨?_,?_⟩
  · have e : (fun h=>(step C B (restored C past h) k (s h)).W) =
        fun h=>M (h,readPacket C k cfg (restored C past h)) :=
      funext (fun h=>(step_mark C B (restored C past h) k (s h)).trans
        (hSame h (restored C past h)).symm)
    rw [e]
    exact hM.comp (measurable_id.prodMk hp)
  · let role : NoiseRole := if cfg.task=.physical then .physical
      else if cfg.task=.decode then .physical else .auxiliary
    have e : (fun h=>(step C B (restored C past h) k (s h)).G) =
        fun h=>taped C past h (cfg.path,role) := by
      funext h
      have hP : (s h).cfg.path=cfg.path := congrArg Layout.path (F.layout h)
      have hT : (s h).cfg.task=cfg.task := congrArg Layout.task (F.layout h)
      simp only [step,readGain,restored,role,hP,hT,WithLp.toLp_ofLp]
    rw [e]
    exact measured C past (cfg.path,role)

end
end ColdStartV13.VisitGaussianV0704Step32HistoryReplay
#print axioms ColdStartV13.VisitGaussianV0704Step32HistoryReplay.revealed
#print axioms ColdStartV13.VisitGaussianV0704Step32HistoryReplay.clock_measurable
