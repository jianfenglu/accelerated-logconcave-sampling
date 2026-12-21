import ColdStartV13.VisitRecursiveGaussian

/-! Replay the recursively certified comparison program from one
named Gaussian tape. The source read labels for auxiliary G and shift
are exactly the controller paths; extra labels are restricted to
inactive and zero-variance cases. -/
namespace ColdStartV13.VisitComparisonReplay

open ColdStartV13.VisitRecursiveGaussian ColdStartV13.VisitNormalizedProgram
open ColdStartV13.VisitController ColdStartV13.VisitArrayConditioning ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitDistinctReferences ColdStartV13.VisitGrid

noncomputable section

inductive GhostRole (p : ℕ) where
  | terminal (path : List (Edge p))
  | inactive (path : List (Edge p)) (column : ℕ)

abbrev ReplayTape (p d : ℕ) :=
  ((List (Edge p) × NoiseRole) ⊕ GhostRole p) → Space d

variable {A K s d : ℕ}

def compiledTapeRead (M : ComparisonModel A K s d)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K) :
    ∀ (k n : ℕ) (cfg : Config (s*A) d) (live : Live A K s d n cfg) (hDepth : n+k+1=K/2),
      ReplayTape (s*A) d → (compile M hA hK hdy hcut k n cfg live hDepth).Tape
  | 0,_,cfg,_,_,ω => ω (.inr (.terminal cfg.path))
  | k+1,n,cfg,live,hDepth,ω => by
    have hd : n+1<K/2 := by omega
    have hChild : (n+1)+k+1=K/2 := by omega
    have hGood := (liveDistinct live).1
    let refs := fun i : Fin cfg.row.refs.length =>
      if (cfg.row.refs.get i).2=0 then terminal (History (s*A) d) d else
        compile M hA hK hdy hcut k (n+1) (refTarget hGood i)
          (Live.reference live (cfg.row.refs.get i).1 (refTarget_is_refer hGood i) hd) hChild
    let outs := fun i : Clock (s*A) =>
      compile M hA hK hdy hcut k (n+1) (outTarget (A:=A) (K:=K) cfg i)
        (Live.output live 0 0 i hd) hChild
    change (((Space d×(∀ i, (refs i).Tape))×Space d)×(∀ i,(outs i).Tape))
    refine (((ω (.inl (cfg.path,.shift)),?_ ),ω (.inl (cfg.path,.auxiliary))),?_)
    · intro i
      change (if (cfg.row.refs.get i).2=0 then terminal (History (s*A) d) d else _).Tape
      split
      · exact ω (.inr (.inactive (.reference (cfg.row.refs.get i).1 :: cfg.path) i.val))
      · exact compiledTapeRead M hA hK hdy hcut k (n+1) (refTarget hGood i)
          (Live.reference live (cfg.row.refs.get i).1 (refTarget_is_refer hGood i) hd) hChild ω
    · intro i
      exact compiledTapeRead M hA hK hdy hcut k (n+1) (outTarget (A:=A) (K:=K) cfg i)
        (Live.output live 0 0 i hd) hChild ω

def replayNormalized (M : ComparisonModel A K s d)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (k n : ℕ) (cfg : Config (s*A) d) (live : Live A K s d n cfg) (hDepth : n+k+1=K/2)
    (h : History (s*A) d) (ω : ReplayTape (s*A) d) : Space d :=
  (compile M hA hK hdy hcut k n cfg live hDepth).run
    (h,compiledTapeRead M hA hK hdy hcut k n cfg live hDepth ω)

theorem replay_terminal {M : ComparisonModel A K s d}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    {n : ℕ} {cfg : Config (s*A) d} (live : Live A K s d n cfg)
    (hDepth : n+0+1=K/2) (h : History (s*A) d) (ω : ReplayTape (s*A) d) :
    replayNormalized M hA hK hdy hcut 0 n cfg live hDepth h ω =
      ω (.inr (.terminal cfg.path)) := rfl

end
end ColdStartV13.VisitComparisonReplay
