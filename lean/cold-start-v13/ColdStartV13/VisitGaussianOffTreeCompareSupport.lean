import ColdStartV13.VisitGaussianOffTreeCompareSupportLayout
import ColdStartV13.VisitGaussianOffTreeCompareSupportStep

namespace ColdStartV13.VisitGaussianOffTreeCompareSupport
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeCompareVisit
noncomputable section
variable {d : ℕ}
local notation "cv" => VisitGaussianOffTreeCompareVisit.visit

private def Agree (C : Data d) (B : ClockBank d) (n n' : Noise C.p d) (k : ℕ) : Prop :=
  ∀ s : State C.p d,
    (∀ a∈nativeSupport C k s.cfg,n a.1 a.2=n' a.1 a.2)→cv C B n k s=cv C B n' k s

private theorem fuel_zero (C : Data d) (B : ClockBank d) (n n' : Noise C.p d) :
    Agree C B n n' 0 := fun _ _=>rfl

private theorem gain_eq (C : Data d) (n n' : Noise C.p d)
    (hcache : ∀ p,n p .physical=n' p .physical) (k : ℕ) (s : State C.p d)
    (ht : ∀ a∈nativeSupport C (k+1) s.cfg,n a.1 a.2=n' a.1 a.2) :
    readGain n s.cfg=readGain n' s.cfg := by
  cases hT : s.cfg.task with
  | physical => simpa [readGain,hT] using hcache s.cfg.path
  | decode => simpa [readGain,hT] using hcache s.cfg.path
  | auxiliary =>
    have H := ht (s.cfg.path,.auxiliary)
      (root_native C k s.cfg .auxiliary (by simp [requestRoles,hT]))
    simpa [readGain,hT] using H

private theorem shift_eq (C : Data d) (n n' : Noise C.p d) (k : ℕ) (s : State C.p d)
    (ht : ∀ a∈nativeSupport C (k+1) s.cfg,n a.1 a.2=n' a.1 a.2) :
    n s.cfg.path .shift=n' s.cfg.path .shift :=
  ht _ (root_native C k s.cfg .shift (by cases s.cfg.task <;> simp [requestRoles]))

private theorem reference_eq (C : Data d) (B : ClockBank d) (n n' : Noise C.p d)
    (k : ℕ) (s : State C.p d) (ih : Agree C B n n' k)
    (ht : ∀ a∈nativeSupport C (k+1) s.cfg,n a.1 a.2=n' a.1 a.2)
    (aw : Addr C.p×ℝ) (haw : aw∈activeRefs s.cfg.row) :
    (reference s aw.1).map (cv C B n k)=(reference s aw.1).map (cv C B n' k) := by
  apply Option.map_congr
  intro s' hT
  exact ih s' (fun a ha=>ht a (reference_subset C k s s' aw haw hT a ha))

private theorem output_eq (C : Data d) (B : ClockBank d) (n n' : Noise C.p d)
    (k : ℕ) (s : State C.p d) (ih : Agree C B n n' k)
    (ht : ∀ a∈nativeSupport C (k+1) s.cfg,n a.1 a.2=n' a.1 a.2)
    (Q : Cube C.p→ColdStartV13.GaussianSobolev.V (Fin d)) (S G : Vec d)
    (i : Clock C.p) (hi : i∈outputClocks C.p s.cfg.task) :
    cv C B n k (output s (gridRows C.q C.L s.cfg S G) Q i)=
      cv C B n' k (output s (gridRows C.q C.L s.cfg S G) Q i) :=
  ih (output s (gridRows C.q C.L s.cfg S G) Q i)
    (fun a ha=>ht a (output_subset C k s S G i hi a ha))

private theorem fuel_next (C : Data d) (B : ClockBank d) (n n' : Noise C.p d)
    (hcache : ∀ p,n p .physical=n' p .physical) (k : ℕ) (ih : Agree C B n n' k) :
    Agree C B n n' (k+1) :=
  fun s ht=>successor C B n n' k s (gain_eq C n n' hcache k s ht)
    (shift_eq C n n' k s ht) (reference_eq C B n n' k s ih ht) (output_eq C B n n' k s ih ht)

private theorem all_fuel (C : Data d) (B : ClockBank d) (n n' : Noise C.p d)
    (hcache : ∀ p,n p .physical=n' p .physical) (k : ℕ) : Agree C B n n' k :=
  Nat.rec (motive:=Agree C B n n') (fuel_zero C B n n') (fuel_next C B n n' hcache) k

/-- After the shared physical cache is fixed, the comparison invocation
only uses the actual finite controller cylinder. It can be replayed
after changing arbitrary coordinates outside that labeled cylinder. -/
theorem congr (C : Data d) (B : ClockBank d) (n n' : Noise C.p d)
    (hcache : ∀ p,n p .physical=n' p .physical) (k : ℕ) (s : State C.p d)
    (ht : ∀ a∈nativeSupport C k s.cfg,n a.1 a.2=n' a.1 a.2) :
    cv C B n k s=cv C B n' k s :=
  all_fuel C B n n' hcache k s ht

end
end ColdStartV13.VisitGaussianOffTreeCompareSupport
#print axioms ColdStartV13.VisitGaussianOffTreeCompareSupport.congr
