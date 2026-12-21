import ColdStartV13.VisitAddressedComparison
import ColdStartV13.VisitZeroVarianceSlots

/-! The normalized nonterminal return is independent of all synthetic
inactive/terminal coordinates, even when the chosen values are arbitrary. -/
namespace ColdStartV13.VisitIgnoreGhosts

open ColdStartV13.VisitAddressedComparison ColdStartV13.VisitComparisonReplay ColdStartV13.VisitRecursiveGaussian
open ColdStartV13.VisitNormalizedProgram ColdStartV13.VisitDistinctReferences
open ColdStartV13.VisitController ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitStorageBridge ColdStartV13.VisitGrid ColdStartV13.VisitGaussianBlocks
open ColdStartV13.VisitShiftVariance ColdStartV13.VisitZeroVarianceSlots
open ColdStartV13.VisitScales ColdStartV13.VisitShift

noncomputable section
variable {A K s d : ℕ}

theorem observe_conditional {p d : ℕ} (b : Prop) [C : Decidable b]
    (r s : CertifiedReturn (History p d) d)
    (rRead : ReplayTape p d → r.Tape) (sRead : ReplayTape p d → s.Tape)
    (h : History p d) (ω : ReplayTape p d) :
    (if b then r else s).run (h,conditionalRead b r s rRead sRead ω) =
      if b then r.run (h,rRead ω) else s.run (h,sRead ω) := by
  cases C <;> rfl

def replayRef (M : ComparisonModel A K s d) (hA : 90≤A) (hK : 16≤K)
    (hdy : K=2^s) (hcut : A^2≤K) (k n : ℕ) {cfg : Config (s*A) d}
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (h : History (s*A) d) (ω : ReplayTape (s*A) d) (i : Fin cfg.row.refs.length) : Space d :=
  if (cfg.row.refs.get i).2=0 then
    ω (.inr (.inactive (.reference (cfg.row.refs.get i).1::cfg.path) i.val))
  else replayNormalized M hA hK hdy hcut k (n+1) (refTarget (liveDistinct live).1 i)
    (Live.reference live (cfg.row.refs.get i).1 (refTarget_is_refer (liveDistinct live).1 i) (by omega))
    (by omega) (referenceHistory (cfg.row.refs.get i).1 h) ω

theorem replay_node (M : ComparisonModel A K s d) (hA : 90≤A) (hK : 16≤K)
    (hdy : K=2^s) (hcut : A^2≤K) (k n : ℕ) {cfg : Config (s*A) d}
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (h : History (s*A) d) (ω : ReplayTape (s*A) d) :
    let W := referenceProjection (Precision.q A K) k cfg
      (packingWithFirst (ω (.inl (cfg.path,.shift)),replayRef M hA hK hdy hcut k n live hDepth h ω))
    let v := (W,ω (.inl (cfg.path,.auxiliary)))
    replayNormalized M hA hK hdy hcut (k+1) n cfg live hDepth h ω =
      sourceReturnProjection (s*A) d k (((M.clock live).final (h.1,v)).2,
        fun i => replayNormalized M hA hK hdy hcut k (n+1) (outTarget (A:=A) (K:=K) cfg i)
          (Live.output live 0 0 i (by omega)) (by omega)
          (outputHistory cfg.scope.length i (M.comparison live) (h,v)) ω) := by
  have hd : n+1<K/2 := by omega
  have hc : n+1+k+1=K/2 := by omega
  have hG := (liveDistinct live).1
  let refs := fun i : Fin cfg.row.refs.length =>
    if (cfg.row.refs.get i).2=0 then terminal (History (s*A) d) d else
      compile M hA hK hdy hcut k (n+1) (refTarget hG i)
        (Live.reference live (cfg.row.refs.get i).1 (refTarget_is_refer hG i) hd) hc
  let readRefs (i : Fin cfg.row.refs.length) : (refs i).Tape :=
    conditionalRead ((cfg.row.refs.get i).2=0) (terminal _ _)
      (compile M hA hK hdy hcut k (n+1) (refTarget hG i)
        (Live.reference live (cfg.row.refs.get i).1 (refTarget_is_refer hG i) hd) hc)
      (fun ω => ω (.inr (.inactive (.reference (cfg.row.refs.get i).1::cfg.path) i.val)))
      (compiledTapeRead M hA hK hdy hcut k (n+1) (refTarget hG i)
        (Live.reference live (cfg.row.refs.get i).1 (refTarget_is_refer hG i) hd) hc) ω
  let observed := fun i => (refs i).run (referenceHistory (cfg.row.refs.get i).1 h,readRefs i)
  have hObs : observed = replayRef M hA hK hdy hcut k n live hDepth h ω := by
    funext i
    exact observe_conditional _ _ _ _ _ _ _
  let W' := referenceProjection (Precision.q A K) (K/2-(n+2)) cfg
    (packingWithFirst (ω (.inl (cfg.path,.shift)),observed))
  let v' := (W',ω (.inl (cfg.path,.auxiliary)))
  change sourceReturnProjection (s*A) d (K/2-(n+2)) (((M.clock live).final (h.1,v')).2,
    fun i => replayNormalized M hA hK hdy hcut k (n+1) (outTarget (A:=A) (K:=K) cfg i)
      (Live.output live 0 0 i hd) hc
      (outputHistory cfg.scope.length i (M.comparison live) (h,v')) ω) = _
  have hN : K/2-(n+2)=k := by omega
  simp only [W',v',hN,hObs]

/-- No new draws are required for any nonterminal auxiliary replay. -/
theorem replay_no_ghosts (M : ComparisonModel A K s d) (hA : 90≤A) (hK : 16≤K)
    (hdy : K=2^s) (hcut : A^2≤K) :
    ∀ (k n : ℕ) (cfg : Config (s*A) d) (live : Live A K s d n cfg)
      (hDepth : n+(k+1)+1=K/2) (h : History (s*A) d) (ω ω' : ReplayTape (s*A) d),
      (∀ t, ω (.inl t)=ω' (.inl t)) →
      replayNormalized M hA hK hdy hcut (k+1) n cfg live hDepth h ω =
        replayNormalized M hA hK hdy hcut (k+1) n cfg live hDepth h ω'
  | 0,n,cfg,live,hDepth,h,ω,ω',he => by
    rw [replay_node,replay_node]
    rw [output_ignores_zero_variance,output_ignores_zero_variance]
    have hs := (live.shift hA hK hdy hcut (by omega)).2
    have hN : K/2-(n+2)=0 := by omega
    rw [hN] at hs
    have hp : 0 < endpoint (R (Precision.q A K) (cfg.row.radius*cfg.row.speed)) := by
      simp only [ForceTree.noiseVariance,zero_mul,sub_zero] at hs
      have hn := Real.sqrt_nonneg (1-(R (Precision.q A K) (cfg.row.radius*cfg.row.speed))^2)
      change 0 < √(1-(R (Precision.q A K) (cfg.row.radius*cfg.row.speed))^2)
      unfold endpoint at hs
      nlinarith
    rw [shift_at_zero _ _ hp,shift_at_zero _ _ hp,he (cfg.path,.shift),he (cfg.path,.auxiliary)]
  | k+1,n,cfg,live,hDepth,h,ω,ω',he => by
    have hd : n+1<K/2 := by omega
    rw [replay_node,replay_node]
    have href : referenceProjection (Precision.q A K) (k+1) cfg
        (packingWithFirst (ω (.inl (cfg.path,.shift)),replayRef M hA hK hdy hcut (k+1) n live hDepth h ω)) =
      referenceProjection (Precision.q A K) (k+1) cfg
        (packingWithFirst (ω' (.inl (cfg.path,.shift)),replayRef M hA hK hdy hcut (k+1) n live hDepth h ω')) := by
      rw [he (cfg.path,.shift)]
      apply reference_ignores_inactive
      intro i hz
      simp only [replayRef,ite_eq_right hz]
      exact replay_no_ghosts M hA hK hdy hcut k (n+1) (refTarget (liveDistinct live).1 i)
        (Live.reference live (cfg.row.refs.get i).1 (refTarget_is_refer (liveDistinct live).1 i) hd) (by omega)
        (referenceHistory (cfg.row.refs.get i).1 h) ω ω' he
    rw [href,he (cfg.path,.auxiliary)]
    congr 2
    funext i
    exact replay_no_ghosts M hA hK hdy hcut k (n+1) (outTarget (A:=A) (K:=K) cfg i)
      (Live.output live 0 0 i hd) (by omega) _ ω ω' he

end
end ColdStartV13.VisitIgnoreGhosts
