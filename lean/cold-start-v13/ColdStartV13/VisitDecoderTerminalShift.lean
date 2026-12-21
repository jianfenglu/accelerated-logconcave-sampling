import ColdStartV13.VisitDecoderAdjustedSlice
import ColdStartV13.VisitIgnoreGhosts

/-! The decoder's last comparison interval has zero reference variance.
Its real shift is the original elementary Gaussian even when the stored
scope is nonempty. The same literal shift formula also covers every
nonterminal interval, by the exact fixed-entry sibling law. -/
namespace ColdStartV13.VisitDecoderTerminalShift

open MeasureTheory ProbabilityTheory WithLp Real
open ColdStartV13.VisitController ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitDistinctReferences ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRecursiveGaussian
open ColdStartV13.VisitRecursiveGaussianActual ColdStartV13.VisitComparisonReplay
open ColdStartV13.VisitConditionalReplay ColdStartV13.VisitReplaySupport
open ColdStartV13.VisitProductionComparison ColdStartV13.VisitAddressedComparison
open ColdStartV13.VisitSubtreeTape ColdStartV13.VisitShiftVariance
open ColdStartV13.VisitGaussianBlocks ColdStartV13.VisitZeroVarianceSlots
open ColdStartV13.VisitDecoderRayTape ColdStartV13.VisitDecoderAdjustedSlice
open ColdStartV13.VisitIgnoreGhosts ColdStartV13.VisitScales ColdStartV13.VisitShift
open scoped ProbabilityTheory

noncomputable section
variable {A K s d n : ℕ} {cfg : Config (s*A) d}

def sourceDecoderPair (U : SourcePrior d) (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (k : ℕ) (depth : n+(k+1)+1=K/2)
    (h : History (s*A) d) (j : ℕ) (ω : Realization d) : Space d×Space d :=
  let ng := rayPair (s*A) j cfg.path ω
  let C := replayRef (actualModel hA hK hdy hcut U) hA hK hdy hcut k n live depth h
    (productionRead decoderTagOf ω)
  (referenceProjection (Precision.q A K) k cfg (packingWithFirst (ng.1,C)),ng.2)

theorem terminal_endpoint_pos (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (depth : n+(0+1)+1=K/2) :
    0<endpoint (R (Precision.q A K) (cfg.row.radius*cfg.row.speed)) := by
  have hz : K/2-(n+2)=0 := by omega
  have hrem := (live.shift hA hK hdy hcut (by omega)).2
  rw [hz] at hrem
  simp only [ForceTree.noiseVariance,zero_mul,sub_zero] at hrem
  let a := endpoint (R (Precision.q A K) (cfg.row.radius*cfg.row.speed))
  have ha : 0≤a := Real.sqrt_nonneg _
  change 0<a
  by_contra! hn
  have he : a=0 := le_antisymm hn ha
  change 5/8≤a^2 at hrem
  rw [he] at hrem
  norm_num at hrem

theorem sourceDecoderPair_zero_eq (U : SourcePrior d) (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (depth : n+(0+1)+1=K/2)
    (h : History (s*A) d) (j : ℕ) (ω : Realization d) :
    sourceDecoderPair U live hA hK hdy hcut 0 depth h j ω=rayPair (s*A) j cfg.path ω := by
  apply Prod.ext
  · exact shift_at_zero _ _ (terminal_endpoint_pos live hA hK hdy hcut depth) _ _
  · rfl

theorem sourceDecoderPair_succ_eq (U : SourcePrior d) (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (k : ℕ) (depth : n+(k+2)+1=K/2)
    (h : History (s*A) d) (j : ℕ) (ω : Realization d) :
    sourceDecoderPair U live hA hK hdy hcut (k+1) depth h j ω=
      adjustedPair U live hA hK hdy hcut depth h j ω := by
  apply Prod.ext
  · change referenceProjection (Precision.q A K) (k+1) cfg
        (packingWithFirst ((rayPair (s*A) j cfg.path ω).1,
          replayRef (actualModel hA hK hdy hcut U) hA hK hdy hcut (k+1) n live depth h
            (productionRead decoderTagOf ω))) =
      referenceProjection (Precision.q A K) (k+1) cfg
        (packingWithFirst ((rayPair (s*A) j cfg.path ω).1,
          sliceReturns U live hA hK hdy hcut depth h ω))
    apply reference_ignores_inactive
    intro i hi
    unfold replayRef
    rw [ite_eq_right hi]
    rfl
  · rfl

/-- Fixed-entry law for the literal normalized shift and actual cache
normal at every internal decoder depth, including the last one. -/
theorem sourceDecoderPair_law (U : SourcePrior d) (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (k : ℕ) (depth : n+(k+1)+1=K/2)
    (h : History (s*A) d) (j : ℕ) :
    (baseMeasure d).map (sourceDecoderPair U live hA hK hdy hcut k depth h j) =
      (stdGaussian (Space d)).prod (stdGaussian (Space d)) := by
  cases k with
  | zero =>
    rw [funext (sourceDecoderPair_zero_eq U live hA hK hdy hcut depth h j),rayPair_law]
  | succ k =>
    rw [funext (sourceDecoderPair_succ_eq U live hA hK hdy hcut k depth h j)]
    exact adjustedPair_law U live hA hK hdy hcut depth h j

/-- The literal source pair depends only on the stage's own cache normal
and raw visit readings when the entry history is held fixed. This is the
support identity needed for a separate adaptive-prefix conditioning
argument, not a law conditioned on a random decoder history. -/
theorem sourceDecoderPair_stage_congr (U : SourcePrior d) (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (k : ℕ) (depth : n+(k+1)+1=K/2) (h : History (s*A) d)
    (j : ℕ) (hpath : cfg.path=rayPath (s*A) j) (ω ω' : Realization d)
    (hBase : readVector ω (VectorTag.decoderBase (p:=s*A) j)=
      readVector ω' (VectorTag.decoderBase (p:=s*A) j))
    (hVisit : ∀ (a : List (Edge (s*A))) r, rayStage a=j → readVector ω (VectorTag.decoderVisit a r)=
      readVector ω' (VectorTag.decoderVisit a r)) :
    sourceDecoderPair U live hA hK hdy hcut k depth h j ω=
      sourceDecoderPair U live hA hK hdy hcut k depth h j ω' := by
  have hshift := hVisit cfg.path .shift ((congrArg rayStage hpath).trans (rayStage_ray (s*A) j))
  have hN : (rayPair (s*A) j cfg.path ω).1=(rayPair (s*A) j cfg.path ω').1 :=
    congrArg (toLp 2) hshift
  have hG : (rayPair (s*A) j cfg.path ω).2=(rayPair (s*A) j cfg.path ω').2 :=
    congrArg (toLp 2) hBase
  cases k with
  | zero =>
    rw [sourceDecoderPair_zero_eq U live hA hK hdy hcut depth h j,
      sourceDecoderPair_zero_eq U live hA hK hdy hcut depth h j]
    exact Prod.ext hN hG
  | succ k =>
    apply Prod.ext
    · change referenceProjection (Precision.q A K) (k+1) cfg
        (packingWithFirst ((rayPair (s*A) j cfg.path ω).1,
          replayRef (actualModel hA hK hdy hcut U) hA hK hdy hcut (k+1) n live depth h
            (productionRead decoderTagOf ω))) =
      referenceProjection (Precision.q A K) (k+1) cfg
        (packingWithFirst ((rayPair (s*A) j cfg.path ω').1,
          replayRef (actualModel hA hK hdy hcut U) hA hK hdy hcut (k+1) n live depth h
            (productionRead decoderTagOf ω')))
      rw [hN]
      apply reference_ignores_inactive
      intro i hi
      simp only [replayRef,ite_eq_right hi]
      have hl := sliceTarget_live live (by omega) i
      apply replay_only_subtree _ hA hK hdy hcut k (n+1) _ hl (by omega)
        (ref_task (liveDistinct live).1 i)
      intro t ht
      obtain ⟨l,hl'⟩ := subtree_suffix _ _ _ (liveDistinct hl).1 (liveDistinct hl).2 ht
      have he : t.1=l++Edge.reference (cfg.row.refs.get i).1::rayPath (s*A) j := by
        rw [hl',show (sliceTarget live i).path=
          Edge.reference (cfg.row.refs.get i).1::cfg.path from ref_path (liveDistinct live).1 i,hpath]
      have hs : rayStage t.1=j := (congrArg rayStage he).trans
        (rayStage_reference_descendant (s*A) j (cfg.row.refs.get i).1 l)
      exact congrArg (toLp 2) (hVisit t.1 t.2 hs)
    · exact hG

end
end ColdStartV13.VisitDecoderTerminalShift

#print axioms ColdStartV13.VisitDecoderTerminalShift.sourceDecoderPair_zero_eq
#print axioms ColdStartV13.VisitDecoderTerminalShift.sourceDecoderPair_law
#print axioms ColdStartV13.VisitDecoderTerminalShift.sourceDecoderPair_stage_congr
