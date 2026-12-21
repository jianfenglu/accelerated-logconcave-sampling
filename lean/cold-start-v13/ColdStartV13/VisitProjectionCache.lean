import ColdStartV13.VisitProjectionWeights

/-!
# Finite physical projection cache and exact path lookup

The cache associates each conditioned internal Gaussian with its actual
physical tree path. Its displayed arithmetic includes comparisons in a
linear scan. Auxiliary and shift Gaussian variables are not stored here.
This permits a later traversal composition to charge path lookup instead
of assuming it is an arbitrary-cost function.
-/

namespace ColdStartV13.VisitProjectionCache

open VisitArithmetic VisitController VisitPackedScope VisitRoutingArithmetic VisitTableArithmetic
open VisitProjectionWeights VisitOuterArithmetic VisitRuleArithmetic

noncomputable section

abbrev Cache (p d : ℕ) := List (List (Edge p) × Vec d)

private def edgeComparison {p : ℕ} (a b : Edge p) : Exec Bool :=
  match a,b with
  | .root i, .root j => ⟨decide (i=j),[.compare,.compare]⟩
  | .output i, .output j => ⟨decide (i=j),[.compare,.compare]⟩
  | .reference a, .reference b =>
    (compareEq a.1 b.1).thenDo fun h =>
      (keyEqRun a.2 b.2).thenDo fun h' => ⟨h && h',[.compare,.compare]⟩
  | _,_ => ⟨false,[.compare]⟩

private theorem edgeComparison_eq {p : ℕ} (a b : Edge p) :
    (edgeComparison a b).value = @decide (a=b) (Classical.propDecidable _) := by
  classical
  cases a <;> cases b <;>
    simp [edgeComparison, Exec.thenDo, compareEq, keyEqRun_exact, Prod.ext_iff]

private theorem edgeComparison_count {p : ℕ} (a b : Edge p) : (edgeComparison a b).tape.length ≤ 9 := by
  cases a <;> cases b <;> simp only [edgeComparison, Exec.thenDo, compareEq, List.length_append,
    List.length_cons, List.length_nil] <;> try omega
  rename_i x y
  have h := keyEqRun_count x.2 y.2
  omega

private def pathComparison {p : ℕ} (a b : List (Edge p)) : Exec Bool :=
  match a,b with
  | [],[] => ⟨true,[.compare]⟩
  | a::as,b::bs =>
    (edgeComparison a b).thenDo fun h =>
      if h then (pathComparison as bs).thenDo fun k => ⟨k,[.compare]⟩ else ⟨false,[.compare]⟩
  | _,_ => ⟨false,[.compare]⟩

private theorem pathComparison_eq {p : ℕ} (a b : List (Edge p)) :
    (pathComparison a b).value = @decide (a=b) (Classical.propDecidable _) := by
  classical
  induction a generalizing b with
  | nil => cases b <;> simp [pathComparison]
  | cons a as ih =>
    cases b with
    | nil => simp [pathComparison]
    | cons b bs =>
      by_cases h : a=b <;> simp [pathComparison, Exec.thenDo, edgeComparison_eq, h, ih]

private theorem pathComparison_count {p : ℕ} (a b : List (Edge p)) :
    (pathComparison a b).tape.length ≤ 10*a.length+1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [pathComparison]
  | cons a as ih =>
    cases b with
    | nil => simp [pathComparison]
    | cons b bs =>
      simp only [pathComparison, Exec.thenDo, List.length_append, List.length_cons]
      have h := edgeComparison_count a b
      have hs := ih bs
      split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

def cacheReadRun {p d : ℕ} (path : List (Edge p)) : Cache p d → Exec (Option (Vec d))
  | [] => Exec.pure none
  | (key,value)::rest => (pathComparison path key).thenDo fun hit =>
    if hit then Exec.pure (some value) else cacheReadRun path rest

def cacheRead {p d : ℕ} (path : List (Edge p)) (table : Cache p d) : Option (Vec d) :=
  (table.find? (fun (key,_) => @decide (path=key) (Classical.propDecidable _))).map Prod.snd

theorem cacheReadRun_exact {p d : ℕ} (path : List (Edge p)) (table : Cache p d) :
    (cacheReadRun path table).value = cacheRead path table := by
  classical
  induction table with
  | nil => rfl
  | cons entry entries ih =>
    rcases entry with ⟨key,value⟩
    by_cases h : path=key
    · simp [cacheReadRun, cacheRead, Exec.thenDo, Exec.pure, pathComparison_eq, h]
    · simp [cacheReadRun, cacheRead, Exec.thenDo, pathComparison_eq, h] at ih ⊢
      exact ih

theorem cacheReadRun_count {p d : ℕ} (path : List (Edge p)) (table : Cache p d) :
    (cacheReadRun path table).tape.length ≤ table.length*(10*path.length+1) := by
  induction table with
  | nil => simp [cacheReadRun, Exec.pure]
  | cons entry entries ih =>
    simp only [cacheReadRun, Exec.thenDo, List.length_append, List.length_cons, Nat.add_mul, one_mul]
    have h := pathComparison_count path entry.1
    split
    · simp only [Exec.pure, List.length_nil]
      omega
    · omega

def cacheFromProjected {p d : ℕ} (paths : List (WeightedPath p)) (Y : List (Vec d)) :
    Vec d × Cache p d :=
  (Y.headD 0,(paths.map Prod.fst).zip Y.tail)

def prepareCacheRun {p d : ℕ} (H : ℕ) (P : Vec d) (s : ℝ) (base : List (Vec d)) :
    Exec (Vec d × Cache p d) :=
  (physicalWeightsRun p H).thenDo fun weights =>
    (projectRun P s (weights.map Prod.snd) base).thenDo fun Y =>
      Exec.pure (cacheFromProjected weights Y)

theorem prepareCacheRun_exact {p d : ℕ} (hp : 1 ≤ p) (H : ℕ) (P : Vec d) (s : ℝ)
    (base : List (Vec d)) :
    (prepareCacheRun (p:=p) H P s base).value =
      cacheFromProjected (physicalWeights p H)
        (conditionalArray P (projectionDirection s ((physicalWeights p H).map Prod.snd)) base) := by
  simp only [prepareCacheRun, Exec.thenDo, Exec.pure, physicalWeightsRun_exact hp, projectRun_exact]

theorem prepareCacheRun_count {p d : ℕ} (hp : 1 ≤ p) (H : ℕ) (P : Vec d) (s : ℝ)
    (base : List (Vec d)) :
    (prepareCacheRun (p:=p) H P s base).tape.length ≤
      2*(((2^p)^2+1)*weightPrepCap p)+4*(physicalWeights p H).length+5+d*(5*base.length+1) := by
  have h := physicalProjectRun_count hp H P s base
  simpa only [prepareCacheRun, physicalProjectRun, Exec.thenDo, Exec.pure, List.append_nil] using h

theorem prepareCacheRun_size {p d : ℕ} (hp : 1 ≤ p) (H : ℕ) (P : Vec d) (s : ℝ)
    (base : List (Vec d)) :
    ((prepareCacheRun (p:=p) H P s base).value.2).length ≤ (physicalWeights p H).length := by
  rw [prepareCacheRun_exact hp]
  simp [cacheFromProjected]

def cacheNoise {p d : ℕ} (table : Cache p d) (fresh : Noise p d) : Noise p d :=
  fun path role => match role with
    | .physical => (cacheRead path table).getD 0
    | .auxiliary => fresh path .auxiliary
    | .shift => fresh path .shift

def cacheGainRun {p d : ℕ} (table : Cache p d) (fresh : Noise p d) (cfg : Config p d) : Exec (Vec d) :=
  (taskEqRun cfg.task .auxiliary).thenDo fun aux =>
    if aux then loadVector .gaussian (fresh cfg.path .auxiliary)
    else (cacheReadRun cfg.path table).thenDo fun y => loadVector .copy (y.getD 0)

theorem cacheGainRun_exact {p d : ℕ} (table : Cache p d) (fresh : Noise p d) (cfg : Config p d) :
    (cacheGainRun table fresh cfg).value = readGain (cacheNoise table fresh) cfg := by
  cases h : cfg.task <;> simp [cacheGainRun, Exec.thenDo, taskEqRun, cacheReadRun_exact, readGain,
    cacheNoise, loadVector_exact, h]

theorem cacheGainRun_count {p d : ℕ} (table : Cache p d) (fresh : Noise p d) (cfg : Config p d) :
    (cacheGainRun table fresh cfg).tape.length ≤
      1+d+(if cfg.task = .auxiliary then 0 else table.length*(10*cfg.path.length+1)) := by
  have hf := loadVector_count .gaussian (fresh cfg.path .auxiliary)
  have hr := cacheReadRun_count cfg.path table
  have hl := loadVector_count .copy ((cacheReadRun cfg.path table).value.getD 0)
  by_cases h : cfg.task = .auxiliary <;>
    simp only [cacheGainRun, Exec.thenDo, taskEqRun, decide_eq_true_eq, h, List.length_append,
      List.length_cons, List.length_nil, ite_true, ite_false] <;> omega

end
end ColdStartV13.VisitProjectionCache
