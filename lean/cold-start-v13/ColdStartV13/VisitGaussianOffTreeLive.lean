import ColdStartV13.VisitGaussianOffTreeSolve
import ColdStartV13.VisitStorageBridge
import ColdStartV13.VisitNoisePathTrace

namespace ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitStorageBridge ColdStartV13.VisitScales ColdStartV13.VisitValidity
open ColdStartV13.VisitDistinctReferences ColdStartV13.VisitNoisePathTrace
open ColdStartV13.VisitGaussianOffTreeSolve
noncomputable section
variable {d : ℕ}

/-- The comparison state is still on a literal native layout, reached
by actual reference and output builders. Readiness includes the exact
schedule and not a separately supplied variance/radius bound. -/
def Ready (C : Data d) (depth remaining : ℕ) (cfg : Config C.p d) : Prop :=
  Live C.A C.k C.s d depth cfg ∧ depth+remaining+1=C.k/2

theorem shapes (C : Data d) {depth : ℕ} {cfg : Config C.p d}
    (h : Live C.A C.k C.s d depth cfg) :
    Good cfg ∧ DistinctConfig cfg := by
  induction h with
  | root task X Z i => exact ⟨initialCfg_good X Z task i,initialDistinct X Z task i⟩
  | reference _ _ hlookup _ ih => exact ⟨(referCfg_good ih.1 hlookup).1,referDistinct ih.2 hlookup⟩
  | output _ S G i _ ih =>
    exact ⟨output_good _ _ _ S G ih.1 i,outputDistinct _ _ _ S G ih.1.1.1 ih.2 i⟩

theorem valid (C : Data d) {b k : ℕ} {cfg : Config C.p d} (h : Ready C b k cfg) :
    Valid C cfg.row.radius (R C.q (cfg.row.radius*cfg.row.speed)) cfg.row.speed := by
  have hA : 90≤C.A := by have := C.hA;omega
  have P := ColdStartV13.VisitCoefficients.fixed_parameters hA C.k16 (rfl : C.k=2^C.s) C.cut
  have hs := (h.1.ready P (by omega)).current.shape
  have he : 2 ∣ C.k := dvd_trans (by decide : 2 ∣ 4) (ColdStartV13.Precision.four_dvd C.k16 (rfl : C.k=2^C.s))
  have hb : b<C.k/2 := by have := h.2;omega
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:= scheduled_row C.k16 (show 1≤C.A by omega) he hb hs
  exact ⟨h1,h2,h3,h4,h5,h6⟩

theorem radicand (C : Data d) {b k : ℕ} {cfg : Config C.p d}
    (h : Ready C b (k+1) cfg) :
    0≤(VisitShift.endpoint (R C.q (cfg.row.radius*cfg.row.speed)))^2 -
      ForceTree.noiseVariance (outputWeight C.p) k * shiftNorm cfg.scope cfg.row^2 := by
  have hA : 90≤C.A := by have := C.hA;omega
  have hb : b+1<C.k/2 := by have := h.2;omega
  have hk : C.k/2-(b+2)=k := by have := h.2;omega
  have hS := (h.1.shift hA C.k16 (rfl : C.k=2^C.s) C.cut hb).2
  rw [hk] at hS
  exact (by norm_num : (0:ℝ)≤5/8).trans hS

theorem root (C : Data d) (task : Task) (X Z : Vec d) (i : Clock C.p) :
    Ready C 0 (C.k/2-1) (initialCfg task X Z i) :=
  ⟨.root task X Z i,by have := C.k16;omega⟩

theorem reference (C : Data d) {b k : ℕ} {cfg cfg' : Config C.p d}
    (h : Ready C b (k+1) cfg) (addr : Addr C.p) (hr : referCfg cfg addr=some cfg') :
    Ready C (b+1) k cfg' := by
  have hh := h.2
  exact ⟨.reference h.1 addr hr (by omega),by omega⟩

theorem output (C : Data d) {b k : ℕ} {cfg : Config C.p d}
    (h : Ready C b (k+1) cfg) (S G : Vec d) (i : Clock C.p) :
    Ready C (b+1) k (outputCfg cfg (gridRows C.q C.L cfg S G) i) := by
  have hh := h.2
  exact ⟨.output h.1 S G i (by omega),by omega⟩

theorem requests_nodup (C : Data d) {b k : ℕ} {cfg : Config C.p d}
    (h : Ready C b k cfg) (grad : Vec d→Vec d) (noise : Noise C.p d) :
    (requests (internalConfigs C.q C.L grad noise k cfg)).Nodup := by
  have hs := shapes C h.1
  exact requests_distinct _ (visit_paths_distinct _ _ _ _ _ _ hs.1 hs.2)

end
end ColdStartV13.VisitGaussianOffTreeLive
#print axioms ColdStartV13.VisitGaussianOffTreeLive.valid
#print axioms ColdStartV13.VisitGaussianOffTreeLive.radicand
#print axioms ColdStartV13.VisitGaussianOffTreeLive.requests_nodup
