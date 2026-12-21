import ColdStartV13.VisitGaussianOffTreeCompareSupportLayout

namespace ColdStartV13.VisitGaussianV0704Step101DecoderExecutableSupport
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeCompareSupport
open ColdStartV13.VisitGaussianOffTreeCompareVisit (State reference)
noncomputable section
variable {d : ℕ}
local notation "run" => VisitController.visit

/-- One original executable call ignores all nonrequested private
fields. The decoder takes just its zero output; references still use
the actual selected original auxiliary calls. -/
private theorem successor (C : Data d) (g : Vec d→Vec d)
    (n n' : Noise C.p d) (k : ℕ) (cfg : Config C.p d)
    (hG : readGain n cfg=readGain n' cfg) (hN : n cfg.path .shift=n' cfg.path .shift)
    (hR : ∀ aw∈activeRefs cfg.row,
      (referCfg cfg aw.1).map (run C.q C.L g n k)=(referCfg cfg aw.1).map (run C.q C.L g n' k))
    (hO : ∀ S G (i : Clock C.p),i∈outputClocks C.p cfg.task→
      run C.q C.L g n k (outputCfg cfg (gridRows C.q C.L cfg S G) i)=
        run C.q C.L g n' k (outputCfg cfg (gridRows C.q C.L cfg S G) i)) :
    run C.q C.L g n (k+1) cfg=run C.q C.L g n' (k+1) cfg := by
  have R : ((activeRefs cfg.row).map fun a=>
      (a.2,((referCfg cfg a.1).map (run C.q C.L g n k)).getD (bad d))) =
      (activeRefs cfg.row).map fun a=>
      (a.2,((referCfg cfg a.1).map (run C.q C.L g n' k)).getD (bad d)) := by
    apply List.map_congr_left
    intro a ha
    rw [hR a ha]
  simp only [VisitController.visit,hG,hN,R]
  by_cases hd : cfg.task=.decode
  · have h0 : (0:Clock C.p)∈outputClocks C.p cfg.task := by simp [outputClocks,hd]
    have he (S G : Vec d) := hO S G 0 h0
    simp only [ite_eq_left hd,he]
  · have he (S G : Vec d) (i : Clock C.p) := hO S G i (by simp [outputClocks,hd])
    simp only [ite_eq_right hd,he]

private def Agree (C : Data d) (g : Vec d→Vec d) (n n' : Noise C.p d) (k : ℕ) : Prop :=
  ∀ cfg : Config C.p d,
    (∀ a∈nativeSupport C k cfg,n a.1 a.2=n' a.1 a.2)→
    run C.q C.L g n k cfg=run C.q C.L g n' k cfg

private theorem ref_eq (C : Data d) (g : Vec d→Vec d) (n n' : Noise C.p d)
    (k : ℕ) (cfg : Config C.p d) (ih : Agree C g n n' k)
    (ht : ∀ a∈nativeSupport C (k+1) cfg,n a.1 a.2=n' a.1 a.2)
    (aw : Addr C.p×ℝ) (haw : aw∈activeRefs cfg.row) :
    (referCfg cfg aw.1).map (run C.q C.L g n k)=(referCfg cfg aw.1).map (run C.q C.L g n' k) := by
  apply Option.map_congr
  intro cfg' hCfg
  let s : State C.p d := ⟨cfg,fun _=>0⟩
  let s' : State C.p d := ⟨cfg',fun _=>0⟩
  have he : reference s aw.1=some s' := by simp only [reference,s,s',hCfg,Option.map_some]
  exact ih cfg' (fun a ha=>ht a (reference_subset C k s s' aw haw he a ha))

private theorem out_eq (C : Data d) (g : Vec d→Vec d) (n n' : Noise C.p d)
    (k : ℕ) (cfg : Config C.p d) (ih : Agree C g n n' k)
    (ht : ∀ a∈nativeSupport C (k+1) cfg,n a.1 a.2=n' a.1 a.2)
    (S G : Vec d) (i : Clock C.p) (hi : i∈outputClocks C.p cfg.task) :
    run C.q C.L g n k (outputCfg cfg (gridRows C.q C.L cfg S G) i)=
      run C.q C.L g n' k (outputCfg cfg (gridRows C.q C.L cfg S G) i) :=
  ih _ (fun a ha=>ht a (output_subset C k ⟨cfg,fun _=>0⟩ S G i hi a ha))

private theorem fix_gain (C : Data d) (n n' : Noise C.p d)
    (hcache : ∀ p,n p .physical=n' p .physical) (k : ℕ) (cfg : Config C.p d)
    (ht : ∀ a∈nativeSupport C (k+1) cfg,n a.1 a.2=n' a.1 a.2) :
    readGain n cfg=readGain n' cfg := by
  cases hT : cfg.task with
  | physical => simpa [readGain,hT] using hcache cfg.path
  | decode => simpa [readGain,hT] using hcache cfg.path
  | auxiliary =>
    have H := ht (cfg.path,.auxiliary)
      (root_native C k cfg .auxiliary (by simp [requestRoles,hT]))
    simpa [readGain,hT] using H

private theorem succ (C : Data d) (g : Vec d→Vec d) (n n' : Noise C.p d)
    (hcache : ∀ p,n p .physical=n' p .physical) (k : ℕ) (ih : Agree C g n n' k) :
    Agree C g n n' (k+1) :=
  fun cfg hs=>successor C g n n' k cfg (fix_gain C n n' hcache k cfg hs)
    (hs _ (root_native C k cfg .shift (by cases cfg.task <;> simp [requestRoles])))
    (ref_eq C g n n' k cfg ih hs) (out_eq C g n n' k cfg ih hs)

/-- Pointwise true executable finite replay, in particular for the
actual decoder arithmetic with its original task/pruned output list.
Not merely the analysis comparator nor equality of final expectations. -/
theorem actual (C : Data d) (g : Vec d→Vec d) (n n' : Noise C.p d)
    (hcache : ∀ p,n p .physical=n' p .physical) (k : ℕ) (cfg : Config C.p d)
    (ht : ∀ a∈nativeSupport C k cfg,n a.1 a.2=n' a.1 a.2) :
    run C.q C.L g n k cfg=run C.q C.L g n' k cfg :=
  (Nat.rec (motive:=Agree C g n n') (fun _ _=>rfl) (succ C g n n' hcache) k) cfg ht

end
end ColdStartV13.VisitGaussianV0704Step101DecoderExecutableSupport
#print axioms ColdStartV13.VisitGaussianV0704Step101DecoderExecutableSupport.actual
