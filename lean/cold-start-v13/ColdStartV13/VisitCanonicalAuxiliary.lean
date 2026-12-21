import ColdStartV13.VisitDecoderAdjustedSlice
import ColdStartV13.VisitCoupledRMS
import ColdStartV13.VisitProjectionCache

/-! The return compared against the actual off-ray auxiliary call is
the unnormalized canonical source replay on the very same visit
addresses. Leaf ghosts vanish; the output child has the copied speed. -/
namespace ColdStartV13.VisitCanonicalAuxiliary

open MeasureTheory WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController
open ColdStartV13.VisitGrid ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitComparisonReplay ColdStartV13.VisitRecursiveGaussian
open ColdStartV13.VisitRecursiveGaussianActual ColdStartV13.VisitNormalizedProgram
open ColdStartV13.VisitAuxClock ColdStartV13.VisitIgnoreGhosts ColdStartV13.VisitAuxiliaryContraction
open ColdStartV13.VisitZeroVarianceSlots ColdStartV13.VisitGaussianBlocks
open ColdStartV13.VisitShiftVariance ColdStartV13.VisitCoupledDiscrepancy
open ColdStartV13.VisitProductionComparison ColdStartV13.VisitDecoderAdjustedSlice
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitProjectionCache
open ColdStartV13.VisitDeterministicDraws ColdStartV13.VisitDistinctReferences
open ColdStartV13.VisitReplaySupport ColdStartV13.VisitCoupledRMS
open scoped BigOperators ENNReal

noncomputable section

structure Parameters (A K s d : ℕ) where
  prior : SourcePrior d
  large : 90≤A
  grid : 16≤K
  dyadic : K=2^s
  cutoff : A^2≤K

variable {A K s d n k : ℕ} {cfg : Config (s*A) d}

def Parameters.model (P : Parameters A K s d) : ComparisonModel A K s d :=
  actualModel P.large P.grid P.dyadic P.cutoff P.prior

def force (P : Parameters A K s d) (cfg : Config (s*A) d)
    (h : History (s*A) d) : Space d :=
  P.prior.force A K cfg.row.radius h.1

def canonicalReturn (P : Parameters A K s d) (k : ℕ)
    (live : Live A K s d n cfg) (hDepth : n+k+1=K/2)
    (h : History (s*A) d) (ω : ReplayTape (s*A) d) : Space d :=
  comparisonReturn (force P cfg h) cfg.row.speed (ForceTree.noiseVariance (outputWeight (s*A)) k)
    (replayNormalized P.model P.large P.grid P.dyadic P.cutoff k n cfg live hDepth h ω)

theorem canonical_terminal (P : Parameters A K s d)
    (live : Live A K s d n cfg) (hDepth : n+0+1=K/2)
    (h : History (s*A) d) (ω : ReplayTape (s*A) d) :
    canonicalReturn P 0 live hDepth h ω = force P cfg h := by
  unfold canonicalReturn
  change comparisonReturn _ _ 0 _ = _
  exact leaf_return _ _ _

def localPair (P : Parameters A K s d) (k : ℕ)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (h : History (s*A) d) (ω : ReplayTape (s*A) d) : Space d×Space d :=
  (referenceProjection (Precision.q A K) k cfg
    (packingWithFirst (ω (.inl (cfg.path,.shift)),replayRef P.model P.large P.grid
      P.dyadic P.cutoff k n live hDepth h ω)),
    ω (.inl (cfg.path,.auxiliary)))

def childHistory (P : Parameters A K s d) (k : ℕ)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (h : History (s*A) d) (ω : ReplayTape (s*A) d) (i : Clock (s*A)) :
    History (s*A) d :=
  outputHistory cfg.scope.length i (P.model.comparison live) (h,localPair P k live hDepth h ω)

def exactGain (P : Parameters A K s d) (k : ℕ)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (h : History (s*A) d) (ω : ReplayTape (s*A) d) : Space d :=
  ((P.model.clock live).final (h.1,localPair P k live hDepth h ω)).2

def canonicalChild (P : Parameters A K s d) (k : ℕ)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (h : History (s*A) d) (ω : ReplayTape (s*A) d) (i : Clock (s*A)) : Space d :=
  canonicalReturn P k (Live.output live 0 0 i (by omega)) (by omega)
    (childHistory P k live hDepth h ω i) ω

def childForce (P : Parameters A K s d) (k : ℕ)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (h : History (s*A) d) (ω : ReplayTape (s*A) d) (i : Clock (s*A)) : Space d :=
  force P (outTarget (A:=A) (K:=K) cfg i) (childHistory P k live hDepth h ω i)

theorem canonical_child_force_actual (P : Parameters A K s d) (k : ℕ)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (h : History (s*A) d) (ω : ReplayTape (s*A) d) (i : Clock (s*A)) :
    childForce P k live hDepth h ω i =
      P.prior.force A K (cubeWidth (Precision.q A K) (Precision.bits A K s) cfg (outIndex i))
        (P.model.comparison live (h,localPair P k live hDepth h ω) (outIndex i)) := rfl

/-- The canonical normalized program, when priced in the exact
physical units at the current node, yields the literal ideal return
used by the point-query discrepancy. -/
theorem canonical_succ (P : Parameters A K s d) (k : ℕ)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (h : History (s*A) d) (ω : ReplayTape (s*A) d) :
    canonicalReturn P (k+1) live hDepth h ω =
      idealAuxReturn (outputWeight (s*A)) cfg.row.speed (exactGain P k live hDepth h ω)
        (force P cfg h) (canonicalChild P k live hDepth h ω) (childForce P k live hDepth h ω) := by
  have hs := (live_geometry live P.large P.grid P.dyadic P.cutoff).2.2.1
  have hδ : cfg.row.speed≠0 := by linarith
  unfold canonicalReturn
  rw [replay_node]
  let Z := fun i : Clock (s*A) => replayNormalized P.model P.large P.grid P.dyadic P.cutoff k
    (n+1) (outTarget (A:=A) (K:=K) cfg i) (Live.output live 0 0 i (by omega))
    (by omega) (childHistory P k live hDepth h ω i) ω
  change comparisonReturn (force P cfg h) cfg.row.speed
    (ForceTree.noiseVariance (outputWeight (s*A)) (k+1))
    (sourceReturnProjection (s*A) d k (exactGain P k live hDepth h ω,Z)) = _
  exact source_return_exact k (force P cfg h) (exactGain P k live hDepth h ω)
    cfg.row.speed hδ (childForce P k live hDepth h ω) Z

/-- On a nonzero reference coefficient, the actual normalized child
label rescales to precisely the canonical comparison return at the
referenced row (using that row's speed, not the caller's). -/
theorem canonical_reference_install (P : Parameters A K s d) (k : ℕ)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (h : History (s*A) d) (ω : ReplayTape (s*A) d) (i : Fin cfg.row.refs.length)
    (hz : (cfg.row.refs.get i).2≠0) :
    let child := refTarget (liveDistinct live).1 i
    let hchild := referenceHistory (cfg.row.refs.get i).1 h
    let hc := Live.reference live (cfg.row.refs.get i).1 (refTarget_is_refer (liveDistinct live).1 i)
      (by omega : n+1<K/2)
    canonicalReturn P k hc (by omega) hchild ω =
      comparisonReturn (force P child hchild) child.row.speed
        (ForceTree.noiseVariance (outputWeight (s*A)) k)
        (replayRef P.model P.large P.grid P.dyadic P.cutoff k n live hDepth h ω i) := by
  dsimp only
  rw [replayRef,ite_eq_right hz]
  rfl

def decoderAuxNoise (cache : Cache (s*A) d) (ω : Realization d) : Noise (s*A) d :=
  cacheNoise cache (fun a r => readVector ω (.decoderVisit a r))

theorem decoder_aux_same_reads (actual : Config (s*A) d)
    (hAux : actual.task=.auxiliary) (hShape : eraseCfg actual=eraseCfg cfg)
    (cache : Cache (s*A) d) (ω : Realization d) :
    (toLp 2 (decoderAuxNoise cache ω actual.path .shift) : Space d)=
      productionRead decoderTagOf ω (.inl (cfg.path,.shift)) ∧
    (toLp 2 (readGain (decoderAuxNoise cache ω) actual) : Space d)=
      productionRead decoderTagOf ω (.inl (cfg.path,.auxiliary)) := by
  have hPath : (eraseCfg actual).path=(eraseCfg cfg).path := congrArg (fun c : Config (s*A) d => c.path) hShape
  change actual.path=cfg.path at hPath
  constructor
  · rw [hPath]
    rfl
  · have hG : readGain (decoderAuxNoise cache ω) actual =
        decoderAuxNoise cache ω actual.path .auxiliary := by simp [readGain,hAux]
    rw [hG,hPath]
    rfl

/-- Same reference address and radius/speed after erasing centers;
hence the actual visit is neither a fallback nor an altered branch. -/
theorem actual_reference_target (actual : Config (s*A) d)
    (hShape : eraseCfg actual=eraseCfg cfg)
    (live : Live A K s d n cfg) (i : Fin cfg.row.refs.length) :
    ∃ raw, referCfg actual (cfg.row.refs.get i).1=some raw ∧
      eraseCfg raw=eraseCfg (refTarget (liveDistinct live).1 i) := by
  let a := (cfg.row.refs.get i).1
  let ideal := refTarget (liveDistinct live).1 i
  have h := refer_erase actual a
  rw [hShape,← refer_erase cfg a,refTarget_is_refer (liveDistinct live).1 i] at h
  cases hp : referCfg actual a with
  | none => rw [hp] at h; cases h
  | some raw =>
    rw [hp] at h
    exact ⟨raw,rfl,Option.some.inj h⟩

/-- The coupled state keeps the real stored center and the signed
center separately. Their paths, coefficient arrays and reference
speeds agree after erasure; both use one original scalar tape. -/
structure State (cfg : Config (s*A) d) where
  raw : Config (s*A) d
  sameShape : eraseCfg raw=eraseCfg cfg
  auxiliary : raw.task=.auxiliary
  comparison : History (s*A) d
  tape : Realization d
  cache : Cache (s*A) d

def State.noise (z : State cfg) : Noise (s*A) d := decoderAuxNoise z.cache z.tape

def State.replay (z : State cfg) : ReplayTape (s*A) d := productionRead decoderTagOf z.tape

theorem State.speed (z : State cfg) : z.raw.row.speed=cfg.row.speed :=
  show (eraseCfg z.raw).row.speed=(eraseCfg cfg).row.speed from
    congrArg (fun c : Config (s*A) d => c.row.speed) z.sameShape

theorem State.radius (z : State cfg) : z.raw.row.radius=cfg.row.radius :=
  show (eraseCfg z.raw).row.radius=(eraseCfg cfg).row.radius from
    congrArg (fun c : Config (s*A) d => c.row.radius) z.sameShape

theorem State.startGain (z : State cfg) (P : Parameters A K s d)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2) :
    (toLp 2 (readGain z.noise z.raw) : Space d) =
      (localPair P k live hDepth z.comparison z.replay).2 :=
  (decoder_aux_same_reads z.raw z.auxiliary z.sameShape z.cache z.tape).2

/-- Install the literal raw output configuration and the exact signed
output history. This is the same auxiliary subtree induction step,
not just a comparison of the resulting marginal laws. -/
def State.output (z : State cfg) (P : Parameters A K s d)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (grad : Vec d→Vec d) (i : Clock (s*A)) :
    State (outTarget (A:=A) (K:=K) cfg i) := by
  let q := Precision.q A K
  let L := Precision.bits A K s
  let raw := outputCfg z.raw (actualGrid q L grad z.noise k z.raw) i
  have hRaw : eraseCfg raw =
      eraseCfg (outputCfg (eraseCfg z.raw) (gridRows q L (eraseCfg z.raw) 0 0) i) := by
    unfold raw actualGrid
    exact output_erase q L z.raw _ _ 0 0 i
  have hCmp := output_erase q L cfg 0 0 0 0 i
  rw [z.sameShape] at hRaw
  exact ⟨raw,hRaw.trans hCmp.symm,z.auxiliary,
    childHistory P k live hDepth z.comparison z.replay i,z.tape,z.cache⟩

/-- A genuine addressed reference child, with the referenced signed
center but *the same* complete prior scope. -/
def State.reference (z : State cfg) (live : Live A K s d n cfg) (i : Fin cfg.row.refs.length) :
    State (refTarget (liveDistinct live).1 i) := by
  let H := actual_reference_target z.raw z.sameShape live i
  let raw := H.choose
  have hShape : eraseCfg raw=eraseCfg (refTarget (liveDistinct live).1 i) := H.choose_spec.2
  have hTask : (eraseCfg raw).task=(eraseCfg (refTarget (liveDistinct live).1 i)).task :=
    congrArg (fun c : Config (s*A) d => c.task) hShape
  change raw.task=(refTarget (liveDistinct live).1 i).task at hTask
  exact ⟨raw,hShape,hTask.trans (ref_task (liveDistinct live).1 i),
    referenceHistory (cfg.row.refs.get i).1 z.comparison,z.tape,z.cache⟩

/-- Install the raw reference and the signed recursive replay at its
true address, with zero auxiliary variance at terminal leaves. -/
theorem installed_reference_return (z : State cfg) (P : Parameters A K s d)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (grad : Vec d→Vec d) (i : Fin cfg.row.refs.length) (hz : (cfg.row.refs.get i).2≠0) :
    let w := z.reference live i
    let hc := Live.reference live (cfg.row.refs.get i).1 (refTarget_is_refer (liveDistinct live).1 i)
      (by omega : n+1<K/2)
    let σ := ForceTree.noiseVariance (outputWeight (s*A)) k
    let ad := (cfg.row.refs.get i).1
    (toLp 2 (refValue (Precision.q A K) (Precision.bits A K s) grad z.noise k z.raw ad) : Space d) -
      comparisonReturn (force P (refTarget (liveDistinct live).1 i) w.comparison)
        (refTarget (liveDistinct live).1 i).row.speed σ
        (replayRef P.model P.large P.grid P.dyadic P.cutoff k n live hDepth z.comparison z.replay i) =
    (toLp 2 ((visit (Precision.q A K) (Precision.bits A K s) grad w.noise k w.raw).value) : Space d) -
      canonicalReturn P k hc (by omega) w.comparison w.replay := by
  intro w hc σ ad
  have hFind : referCfg z.raw ad=some w.raw := (actual_reference_target z.raw z.sameShape live i).choose_spec.1
  have hwComp : w.comparison=referenceHistory ad z.comparison := rfl
  have hwNoise : w.noise=z.noise := rfl
  have hwTape : w.replay=z.replay := rfl
  rw [hwNoise,hwComp,hwTape,canonical_reference_install P k live hDepth _ _ i hz]
  unfold refValue
  rw [hFind]
  rfl

variable {Ω : Type*}

/-- Exact input to the already checked same-tape midpoint return
bound. The only variable call input here is the coupled entry state. -/
def instantiate (P : Parameters A K s d) (live : Live A K s d n cfg)
    (hDepth : n+(k+1)+1=K/2) (grad : Vec d→Vec d) (states : Ω→State cfg) :
    Auxiliary (Ω:=Ω) (s*A) d (Precision.q A K) (Precision.bits A K s) k where
  cfg := fun ω => (states ω).raw
  noise := fun ω => (states ω).noise
  grad := grad
  δ := cfg.row.speed
  speed := fun ω => (states ω).speed
  auxiliary := fun ω => (states ω).auxiliary
  exactGain := fun ω => (exactGain P k live hDepth (states ω).comparison (states ω).replay).ofLp
  Q := fun ω => (force P cfg (states ω).comparison).ofLp
  compareChild := fun ω i => (canonicalChild P k live hDepth (states ω).comparison (states ω).replay i).ofLp
  childForce := fun ω i => (childForce P k live hDepth (states ω).comparison (states ω).replay i).ofLp

theorem installed_child_error (P : Parameters A K s d) (live : Live A K s d n cfg)
    (hDepth : n+(k+1)+1=K/2) (grad : Vec d→Vec d) (states : Ω→State cfg)
    (i : Clock (s*A)) (ω : Ω) :
    let z := (states ω).output P live hDepth grad i
    childError (instantiate P live hDepth grad states) i ω =
      (toLp 2 ((visit (Precision.q A K) (Precision.bits A K s) grad z.noise k z.raw).value) : Space d) -
        canonicalReturn P k (Live.output live 0 0 i (by omega)) (by omega) z.comparison z.replay := by
  intro z
  simp only [childError,instantiate,WithLp.toLp_sub,WithLp.toLp_ofLp]
  rfl

theorem installed_return_error (P : Parameters A K s d) (live : Live A K s d n cfg)
    (hDepth : n+(k+1)+1=K/2) (grad : Vec d→Vec d) (states : Ω→State cfg) (ω : Ω) :
    let z := states ω
    returnError (instantiate P live hDepth grad states) ω =
      (toLp 2 ((visit (Precision.q A K) (Precision.bits A K s) grad z.noise (k+1) z.raw).value) : Space d) -
        canonicalReturn P (k+1) live hDepth z.comparison z.replay := by
  intro z
  rw [canonical_succ]
  simp only [returnError,instantiate,idealAuxReturn,WithLp.toLp_sub,WithLp.toLp_add,
    WithLp.toLp_smul,WithLp.toLp_ofLp,ForceTree.mean,WithLp.toLp_sum,z]

end
end ColdStartV13.VisitCanonicalAuxiliary

#print axioms ColdStartV13.VisitCanonicalAuxiliary.canonical_terminal
#print axioms ColdStartV13.VisitCanonicalAuxiliary.canonical_succ
#print axioms ColdStartV13.VisitCanonicalAuxiliary.canonical_reference_install
#print axioms ColdStartV13.VisitCanonicalAuxiliary.decoder_aux_same_reads
#print axioms ColdStartV13.VisitCanonicalAuxiliary.actual_reference_target
#print axioms ColdStartV13.VisitCanonicalAuxiliary.State.output
#print axioms ColdStartV13.VisitCanonicalAuxiliary.installed_child_error
#print axioms ColdStartV13.VisitCanonicalAuxiliary.installed_return_error
#print axioms ColdStartV13.VisitCanonicalAuxiliary.installed_reference_return
