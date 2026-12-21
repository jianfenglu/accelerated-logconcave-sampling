import ColdStartV13.VisitGaussianOffTreeCompareSupport
import ColdStartV13.VisitGaussianOffTreeHistoryState
import ColdStartV13.VisitGaussianOffTreeNativeCylinder
import ColdStartV13.VisitGaussianOffTreeStoredForces

namespace ColdStartV13.VisitGaussianOffTreeFiniteReplay
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeCompareSupport ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeHistoryState ColdStartV13.VisitGaussianOffTreeRequestLayout
open ColdStartV13.VisitGaussianSupply MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

abbrev Slot (C : Data d) (k : ℕ) (cfg : Config C.p d) :=
  Fin (nativeSupport C k cfg).length

/-- The actual finite restriction of the original source. Cache reads
remain separate, because their array was revealed in the history. -/
def project (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (n : Noise C.p d) (j : Slot C k cfg) : E :=
  let a := (nativeSupport C k cfg).get j
  toLp 2 (n a.1 a.2)

open Classical in
def inflate (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (cache : List (Edge C.p)→Vec d) (z : Slot C k cfg→E) : Noise C.p d :=
  fun path role=>
    if role=.physical then cache path
    else if ha : (path,role)∈nativeSupport C k cfg then
      fun j => z (Classical.choose (List.mem_iff_get.mp ha)) j
    else 0

/-- Every actual native request is reproduced pointwise. For the
cached role the equality is by the same already revealed array, not
by introducing an extra elementary Gaussian. -/
theorem inflate_project (C : Data d) (k : ℕ) (cfg : Config C.p d) (n : Noise C.p d)
    (a : List (Edge C.p)×NoiseRole) (ha : a∈nativeSupport C k cfg) :
    inflate C k cfg (fun p=>n p .physical) (project C k cfg n) a.1 a.2=n a.1 a.2 := by
  rcases a with ⟨p,role⟩
  by_cases h : role=.physical
  · subst role
    simp [inflate]
  · unfold inflate
    simp only [h,ite_false,dite_eq_left ha,project]
    rw [Classical.choose_spec (List.mem_iff_get.mp ha)]

/-- Exact replay on the owned finite tape, not just equality in law.
The layout witness permits the fixed tape to be read using a nominal
comparison state that never depends on any elementary noise. -/
theorem replay (C : Data d) (B : ClockBank d) (n : Noise C.p d) (k : ℕ)
    (cfg : Config C.p d) (s : State C.p d) (hs : layout s.cfg=layout cfg) :
    visit C B (inflate C k cfg (fun p=>n p .physical) (project C k cfg n)) k s = visit C B n k s := by
  apply VisitGaussianOffTreeCompareSupport.congr
  · intro p
    simp [inflate]
  · intro a ha
    have hReq : nativeSupport C k s.cfg=nativeSupport C k cfg :=
      requests_eq C.q C.L _ _ _ _ k hs
    exact inflate_project C k cfg n a (hReq ▸ ha)

/-- Measured history output of a coupled auxiliary traversal, read
from a finite product of genuine private Gaussian vectors. -/
def centered (C : Data d) (B : ClockBank d) (k : ℕ)
    (cfg : Config C.p d) (s : State C.p d) (z : Slot C k cfg→E) : E :=
  let n := inflate C k cfg (fun _=>0) z
  (visit C B n k s).ret - C.frame.force s.cfg.row.radius (center s)

/-- This is the required fixed-depth induction proposition. It records
measurability on the same history and exact centered law in each of
its private fibers. A future output subtree is not part of the state. -/
def Invariant (C : Data d) (B : ClockBank d) (k : ℕ) : Prop :=
  ∀ {H : Type*} [MeasurableSpace H] {b : ℕ} {cfg : Config C.p d}
    (s : H→State C.p d) (_ : Family C b k cfg s)
    (_ : ∀h,VisitGaussianOffTreeStoredForces.Consistent C (s h)) (_ : cfg.task=.auxiliary),
    let γ := stdGaussian E
    let Γ := Measure.pi (fun _ : Slot C k cfg => γ)
    let c := Real.sqrt (ForceTree.noiseVariance (outputWeight C.p) k)/cfg.row.speed
    Measurable (fun p : H×(Slot C k cfg→E)=>centered C B k cfg (s p.1) p.2) ∧
      ∀ h,Γ.map (centered C B k cfg (s h))=γ.map (fun z : E=>c • z)

theorem base (C : Data d) (B : ClockBank d) : Invariant C B 0 := by
  intro H _ b cfg s S _ task γ Γ c
  have he (h : H) : (s h).cfg.task=.auxiliary :=
    (congrArg Layout.task (S.layout h)).trans task
  have h₀ (h : H) (z : Slot C 0 cfg→E) :
      centered C B 0 cfg (s h) z=0 := by
    have hd : (s h).cfg.task≠.decode := by rw [he h];decide
    simp [centered,VisitGaussianOffTreeCompareVisit.visit,hd]
  refine ⟨?_,?_⟩
  · simpa only [h₀] using (measurable_const : Measurable (fun _ : H×(Slot C 0 cfg→E)=> (0:E)))
  · intro h
    have hC : c=0 := by simp [c,ForceTree.noiseVariance]
    have hz : centered C B 0 cfg (s h)=(fun _=>0 : (Slot C 0 cfg→E)→E) := funext (h₀ h)
    simp [hC,hz,Measure.map_const]
end
end ColdStartV13.VisitGaussianOffTreeFiniteReplay
#print axioms ColdStartV13.VisitGaussianOffTreeFiniteReplay.replay
#print axioms ColdStartV13.VisitGaussianOffTreeFiniteReplay.base
