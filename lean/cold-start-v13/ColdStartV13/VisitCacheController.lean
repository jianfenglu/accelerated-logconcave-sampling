import ColdStartV13.VisitProjectionRoutingBudget

/-!
# The cache-backed recursive traversal

At an actual physical internal call, lookup happens before local arithmetic
and the local step consumes that stored candidate. Auxiliary calls keep
their fresh independent input. The decoder continues to use the unconditioned
runner and terminates before its physical leaf gradient.
-/

namespace ColdStartV13.VisitCacheController

open VisitArithmetic VisitController VisitPackedScope VisitRoutingArithmetic VisitChargedController
open VisitProjectionCache VisitProjectionWeights VisitChargedTraversal VisitTraversalSetup
open VisitTableArithmetic VisitDenseArithmetic VisitVectorArithmetic VisitRuleArithmetic VisitGrid

noncomputable section

def bindPhysical {p d : ℕ} (fresh : Noise p d) (Y : Vec d) : Noise p d :=
  fun path role => match role with
    | .physical => Y
    | .auxiliary => fresh path .auxiliary
    | .shift => fresh path .shift

theorem chargedStep_ext_noise {p d : ℕ} (q L σ₂ : ℝ) (f g : Noise p d)
    (run : PackedConfig p d → Exec (Result d)) (cfg : PackedConfig p d)
    (hga : readGain f cfg.abstract = readGain g cfg.abstract)
    (hsh : f cfg.path .shift = g cfg.path .shift) :
    chargedStep q L σ₂ f run cfg = chargedStep q L σ₂ g run cfg := by
  have he : gainRun f cfg.abstract = gainRun g cfg.abstract := by
    unfold gainRun
    by_cases h : cfg.abstract.task = .auxiliary
    · have he' : f cfg.abstract.path .auxiliary = g cfg.abstract.path .auxiliary := by
        simpa [readGain, h, show cfg.abstract.task ≠ .physical by simp [h],
          show cfg.abstract.task ≠ .decode by simp [h]] using hga
      simp only [taskEqRun, Exec.thenDo, decide_eq_true_eq, h, ite_true, he']
    · have he' : f cfg.abstract.path .physical = g cfg.abstract.path .physical := by
        cases ht : cfg.abstract.task <;> simp [readGain, ht] at hga h ⊢
        all_goals exact hga
      simp only [taskEqRun, Exec.thenDo, decide_eq_true_eq, h, ite_false, he']
  simp only [chargedStep, he, hsh]

def cacheStep {p d : ℕ} (q L σ₂ : ℝ) (table : Cache p d) (fresh : Noise p d)
    (run : PackedConfig p d → Exec (Result d)) (cfg : PackedConfig p d) : Exec (Result d) :=
  (taskEqRun cfg.task .auxiliary).thenDo fun aux =>
    if aux then chargedStep q L σ₂ fresh run cfg
    else (cacheReadRun cfg.path table).thenDo fun Y =>
      chargedStep q L σ₂ (bindPhysical fresh (Y.getD 0)) run cfg

theorem cacheStep_base {p d : ℕ} (q L σ₂ : ℝ) (table : Cache p d) (fresh : Noise p d)
    (run : PackedConfig p d → Exec (Result d)) (cfg : PackedConfig p d) :
    let base := chargedStep q L σ₂ (cacheNoise table fresh) run cfg
    cacheStep q L σ₂ table fresh run cfg =
      ⟨base.value,[.compare] ++
        (if cfg.task = .auxiliary then [] else (cacheReadRun cfg.path table).tape) ++ base.tape⟩ := by
  dsimp only
  by_cases h : cfg.task = .auxiliary
  · have hh : cfg.abstract.task = .auxiliary := h
    have he := chargedStep_ext_noise q L σ₂ fresh (cacheNoise table fresh) run cfg
      (by simp [readGain, hh, cacheNoise]) rfl
    simp only [cacheStep, taskEqRun, Exec.thenDo, decide_eq_true_eq, h, ite_true, he, List.append_nil]
  · have hx := cacheReadRun_exact cfg.path table
    have he := chargedStep_ext_noise q L σ₂ (bindPhysical fresh ((cacheReadRun cfg.path table).value.getD 0))
      (cacheNoise table fresh) run cfg (by
        simp only [readGain, bindPhysical, cacheNoise]
        rw [hx]
        rfl) rfl
    simp only [cacheStep, taskEqRun, Exec.thenDo, decide_eq_true_eq, h, ite_false, he, List.append_assoc]

def cacheVisitRun {p d : ℕ} (q L : ℝ) (variance : ℕ → ℝ) (gradient : Vec d → Vec d)
    (table : Cache p d) (fresh : Noise p d) : ℕ → PackedConfig p d → Exec (Result d)
  | 0,cfg => visitRun q L variance gradient fresh 0 cfg
  | k+1,cfg => cacheStep q L (variance k) table fresh (cacheVisitRun q L variance gradient table fresh k) cfg

theorem cacheVisitRun_exact {p d : ℕ} (hp : 1 ≤ p) (q L : ℝ) (variance : ℕ → ℝ)
    (gradient : Vec d → Vec d) (table : Cache p d) (fresh : Noise p d) (k : ℕ)
    (hvar : ∀ i < k, variance i = ForceTree.noiseVariance (outputWeight p) i) (cfg : PackedConfig p d) :
    (cacheVisitRun q L variance gradient table fresh k cfg).value =
      visit q L gradient (cacheNoise table fresh) k cfg.abstract := by
  induction k generalizing cfg with
  | zero =>
    by_cases h : cfg.task = .decode <;>
      simp [cacheVisitRun, visitRun, visit, taskEqRun, Exec.thenDo, Exec.pure, PackedConfig.abstract, h]
  | succ k ih =>
    rw [cacheVisitRun, cacheStep_base]
    change (chargedStep q L (variance k) (cacheNoise table fresh)
      (cacheVisitRun q L variance gradient table fresh k) cfg).value = _
    rw [chargedStep_exact hp _ _ _ _ _ (visit q L gradient (cacheNoise table fresh) k) _]
    · rw [hvar k (Nat.lt_succ_self _)]
      rfl
    · exact fun y => ih (fun i hi => hvar i (by omega)) y

def cacheRootCallRun {p d : ℕ} (q L : ℝ) (k : ℕ) (variance : ℕ → ℝ)
    (gradient : Vec d → Vec d) (table : Cache p d) (fresh : Noise p d)
    (block : PackedTable p d) (i : Clock p) : Exec (ℝ × Result d) :=
  (fejerRun (2*p) (gridN p) i).thenDo fun w =>
    (rootReadRun block .physical i).thenDo fun cfg =>
      (cacheVisitRun q L variance gradient table fresh k cfg).thenDo fun y =>
        Exec.pure (w,y)

theorem cacheRootCallRun_exact {p d : ℕ} (hp : 1 ≤ p) (q L : ℝ) (k : ℕ) (var : ℕ → ℝ)
    (hv : ∀ a < k, var a = ForceTree.noiseVariance (outputWeight p) a) (gradient : Vec d → Vec d)
    (table : Cache p d) (fresh : Noise p d) (X Z : Vec d) (i : Clock p) :
    (cacheRootCallRun q L k var gradient table fresh (rootBlock X Z) i).value =
      (Quadrature.fejer (gridN p) i, visit q L gradient (cacheNoise table fresh) k (initialCfg .physical X Z i)) := by
  have ho : Quadrature.order (gridN p) = 2^(2*p) := by
    rw [order_gridN p hp, Nat.mul_comm 2 p, pow_mul]
  simp only [cacheRootCallRun, Exec.thenDo, Exec.pure, rootReadRun_exact, fejerRun_exact ho]
  rw [cacheVisitRun_exact hp q L var gradient table fresh k hv, packedRoot_abstract]

def cachePhysicalRun {p d : ℕ} (q L : ℝ) (k : ℕ) (X Z : Vec d)
    (gradient : Vec d → Vec d) (table : Cache p d) (fresh : Noise p d) : Exec (Result d) :=
  (rootSetupRun p X Z).thenDo fun block =>
    (varianceRun p k).thenDo fun var =>
      (rootIndicesRun p).thenDo fun ix =>
        (mapRun (cacheRootCallRun q L k (readCell var) gradient table fresh block) ix).thenDo fun children =>
          (accumulateRun children).thenDo fun y =>
            Exec.pure ⟨y,none,.descend (children.map fun c => c.2.trace)⟩

theorem cachePhysicalRun_exact {p d : ℕ} (hp : 1 ≤ p) (q L : ℝ) (k : ℕ) (X Z : Vec d)
    (gradient : Vec d → Vec d) (table : Cache p d) (fresh : Noise p d) :
    (cachePhysicalRun q L k X Z gradient table fresh).value =
      physicalTraverse q L k X Z gradient (cacheNoise table fresh) := by
  have hv a (ha : a < k) := varianceRun_exact hp ha
  simp only [cachePhysicalRun, Exec.thenDo, Exec.pure, rootSetupRun_exact p hp,
    rootIndicesRun_exact, mapRun_exact, accumulateRun_exact, physicalTraverse]
  simp only [cacheRootCallRun_exact hp q L k _ hv gradient table fresh X Z]

end
end ColdStartV13.VisitCacheController
