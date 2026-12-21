import ColdStartV13.VisitGaussianV0704Step77DecoderZeroPath

namespace ColdStartV13.VisitGaussianV0704Step87DecoderRestrictedTape
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitNoisePathTrace
open ColdStartV13.VisitDecoderArithmeticCore ColdStartV13.VisitProjectionCache
noncomputable section
variable {p d : ℕ}

private theorem auxiliary_lookup {cfg cfg' : Config p d} {a : Addr p} (h : referCfg cfg a=some cfg') :
    cfg'.task=.auxiliary := by
  unfold referCfg at h
  cases e : cfg.scope.getRow a with
  | none => simp only [e,Option.map_none,reduceCtorEq] at h
  | some r =>
    have H := Option.some.inj (by simpa only [e,Option.map_some] using h)
    rw [←H]

private theorem gen_eq {q L : ℝ} {g : Vec d→Vec d} {n n' : Noise p d} {k : ℕ}
    {cfg : Config p d} (hg : readGain n cfg=readGain n' cfg)
    (hs : n cfg.path .shift=n' cfg.path .shift)
    (hSub : ∀ cfg' a,referCfg cfg a=some cfg'→
      visit q L g n k cfg'=visit q L g n' k cfg') :
    generatedTable q L g n k cfg=generatedTable q L g n' k cfg := by
  have hR : ((activeRefs cfg.row).map (fun aw=>(aw.2,
      ((referCfg cfg aw.1).map (visit q L g n k)).getD (bad d))))=
      (activeRefs cfg.row).map (fun aw=>(aw.2,((referCfg cfg aw.1).map (visit q L g n' k)).getD (bad d))) := by
    apply List.map_congr_left
    intro aw _
    cases e : referCfg cfg aw.1 with
    | none => rfl
    | some cfg' => simp only [Option.map_some,Option.getD_some,hSub cfg' aw.1 e]
  unfold generatedTable
  rw [hg,hs,hR]

set_option maxHeartbeats 340000 in
/-- No auxiliary descendant ever reads a physical-cache noise.
This is an exact recursive invariant of the native executable. -/
theorem auxiliary (q L : ℝ) (g : Vec d→Vec d) (n n' : Noise p d)
    (hA : ∀ a,n a .auxiliary=n' a .auxiliary) (hS : ∀ a,n a .shift=n' a .shift)
    (k : ℕ) (cfg : Config p d) (ht : cfg.task=.auxiliary) :
    visit q L g n k cfg=visit q L g n' k cfg := by
  induction k generalizing cfg with
  | zero => rfl
  | succ k ih =>
    have hg : readGain n cfg=readGain n' cfg := by simpa [readGain,ht] using hA cfg.path
    have hC (cfg' : Config p d) (a : Addr p) (e : referCfg cfg a=some cfg') :
        visit q L g n k cfg'=visit q L g n' k cfg' := ih cfg' (auxiliary_lookup e)
    have hR : ((activeRefs cfg.row).map (fun aw=>(aw.2,
        ((referCfg cfg aw.1).map (visit q L g n k)).getD (bad d))))=
        (activeRefs cfg.row).map (fun aw=>(aw.2,((referCfg cfg aw.1).map (visit q L g n' k)).getD (bad d))) := by
      apply List.map_congr_left
      intro aw _
      cases e : referCfg cfg aw.1 with
      | none => rfl
      | some cfg' => simp only [Option.map_some,Option.getD_some,hC cfg' aw.1 e]
    rw [visit,visit]
    simp only [ht,reduceCtorEq,ite_false,ite_true,hg,hS,hR]
    have hc (i : Clock p) := ih (outputCfg cfg (generatedTable q L g n' k cfg) i) ht
    change (⟨_,none,_⟩ : Result d)=_
    simp only [generatedTable] at hc
    simp only [hc]

/-- In decode mode only the requested first-root/output-zero
physical cache vector is read at each level. The unconditioned
full analysis tape may differ at every omitted physical path. -/
theorem decoder (q L : ℝ) (g : Vec d→Vec d) (n n' : Noise p d)
    (hA : ∀ a,n a .auxiliary=n' a .auxiliary) (hS : ∀ a,n a .shift=n' a .shift)
    (k : ℕ) (cfg : Config p d) (ht : cfg.task=.decode)
    (h : ∀ a∈decoderPaths cfg.path k,n a .physical=n' a .physical) :
    (visit q L g n k cfg).output=(visit q L g n' k cfg).output := by
  induction k generalizing cfg with
  | zero => rfl
  | succ k ih =>
    have hg : readGain n cfg=readGain n' cfg := by
      have he := h cfg.path (List.mem_cons_self)
      simpa [readGain,ht] using he
    have he := gen_eq hg (hS cfg.path) (fun cfg' _ ha=>auxiliary q L g n n' hA hS k cfg' (auxiliary_lookup ha))
    rw [visit,visit,ite_eq_left ht,ite_eq_left ht]
    change (visit q L g n k (outputCfg cfg (generatedTable q L g n k cfg) 0)).output=
      (visit q L g n' k (outputCfg cfg (generatedTable q L g n' k cfg) 0)).output
    rw [he]
    exact ih _ ht (fun a ha=>h a (List.mem_cons_of_mem _ ha))

private theorem cache_map (n : Noise p d) (l : List (List (Edge p))) (a : List (Edge p))
    (h : a∈l) :
    (cacheRead a (l.zip (l.map fun b=>n b .physical))).getD 0=n a .physical := by
  classical
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases e : a=b
    · subst b
      simp [cacheRead]
    · have hl : a∈l := (List.mem_cons.mp h).resolve_left e
      simpa [cacheRead,List.find?_cons,e] using ih hl

/-- Exact cache-backed decoder uses only the projection of the same
unconditioned full tape onto its literal scheduled decoder paths. -/
theorem from_cache (q L : ℝ) (g : Vec d→Vec d) (n : Noise p d) (k : ℕ) (X Z : Vec d) :
    let l:=initialDecoderPaths p k
    let base:=l.map (fun a=>n a .physical)
    (decodeTraverse q L k X Z g (cacheNoise (l.zip base) n)).output=
      (decodeTraverse q L k X Z g n).output := by
  intro l base
  unfold decodeTraverse
  apply decoder q L g (cacheNoise (l.zip base) n) n (fun _=>rfl) (fun _=>rfl) k _ rfl
  intro a ha
  exact cache_map n l a ha

end
end ColdStartV13.VisitGaussianV0704Step87DecoderRestrictedTape
#print axioms ColdStartV13.VisitGaussianV0704Step87DecoderRestrictedTape.auxiliary
#print axioms ColdStartV13.VisitGaussianV0704Step87DecoderRestrictedTape.from_cache
