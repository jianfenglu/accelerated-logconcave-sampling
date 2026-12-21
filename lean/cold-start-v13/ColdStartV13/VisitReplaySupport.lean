import ColdStartV13.VisitProductionComparison
import ColdStartV13.VisitSubtreeTape

/-! Exact local real-tape support for normalized auxiliary comparison.
All real reads lie in the existing source auxiliary subtree cylinder. -/
namespace ColdStartV13.VisitReplaySupport

open ColdStartV13.VisitAddressedComparison ColdStartV13.VisitIgnoreGhosts
open ColdStartV13.VisitComparisonReplay ColdStartV13.VisitRecursiveGaussian
open ColdStartV13.VisitNormalizedProgram ColdStartV13.VisitDistinctReferences
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitController
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitGrid ColdStartV13.VisitGaussianBlocks ColdStartV13.VisitShiftVariance
open ColdStartV13.VisitZeroVarianceSlots ColdStartV13.VisitNoisePathTrace
open ColdStartV13.VisitDeterministicDraws ColdStartV13.VisitSubtreeTape
open ColdStartV13.VisitScales ColdStartV13.VisitShift
open MeasureTheory ProbabilityTheory

noncomputable section

theorem ref_task {p d : ℕ} {cfg : Config p d} (hG : Good cfg) (i : Fin cfg.row.refs.length) :
    (refTarget hG i).task = .auxiliary := by
  have h := refTarget_is_refer hG i
  unfold referCfg at h
  cases hh : cfg.scope.getRow (cfg.row.refs.get i).1 with
  | none => rw [hh] at h; cases h
  | some row =>
    simp only [hh,Option.map_some,Option.some.injEq] at h
    rw [← h]

theorem parent_mem {p d : ℕ} (q L : ℝ) (k : ℕ) {cfg : Config p d}
    (ht : cfg.task=.auxiliary) (role : NoiseRole) (hr : role=.shift ∨ role=.auxiliary) :
    (cfg.path,role) ∈ subtreeTape q L (k+1) cfg := by
  rw [← partition_flatten,partition_by_role]
  apply List.mem_flatten.mpr
  refine ⟨nodeTape cfg,List.mem_cons_self,?_⟩
  rcases hr with rfl|rfl <;> simp [nodeTape,requests,requestRoles,ht]

theorem reference_mem {p d : ℕ} (q L : ℝ) (k : ℕ) {cfg : Config p d}
    (hG : Good cfg) (i : Fin cfg.row.refs.length) (hz : (cfg.row.refs.get i).2≠0)
    {t : Request p} (h : t ∈ subtreeTape q L k (refTarget hG i)) :
    t ∈ subtreeTape q L (k+1) cfg := by
  rw [← partition_flatten,partition_by_role]
  apply List.mem_flatten.mpr
  refine ⟨subtreeTape q L k (refTarget hG i),List.mem_cons_of_mem _ (List.mem_append_left _ ?_),h⟩
  apply List.mem_map.mpr
  refine ⟨cfg.row.refs.get i, List.mem_filter.mpr ⟨List.get_mem _ i,by simpa using hz⟩,?_⟩
  rw [refTarget_is_refer hG i]
  rfl

theorem output_mem {A K s d : ℕ} (k : ℕ) {cfg : Config (s*A) d}
    (ht : cfg.task=.auxiliary) (i : Clock (s*A))
    {t : Request (s*A)} (h : t ∈ subtreeTape (Precision.q A K) (Precision.bits A K s) k
      (outTarget (A:=A) (K:=K) cfg i)) :
    t ∈ subtreeTape (Precision.q A K) (Precision.bits A K s) (k+1) cfg := by
  let q := Precision.q A K
  let L : ℝ := Precision.bits A K s
  let v := outputCfg cfg (generatedTable q L (0 : Vec d → Vec d) (fun _ _ => 0) k cfg) i
  have he : eraseCfg (outTarget (A:=A) (K:=K) cfg i) = eraseCfg v := by
    unfold outTarget v generatedTable
    rw [output_erase q L cfg 0 0 0 0 i]
    exact (output_erase q L cfg _ _ 0 0 i).symm
  have eq := tape_actual q L k _ v he (0 : Vec d → Vec d) (fun _ _ => 0)
  change subtreeTape q L k v = _ at eq
  rw [← partition_flatten,partition_by_role]
  apply List.mem_flatten.mpr
  refine ⟨subtreeTape q L k v,List.mem_cons_of_mem _ (List.mem_append_right _ ?_),eq ▸ h⟩
  apply List.mem_map.mpr
  refine ⟨i,?_,rfl⟩
  unfold outputClocks
  rw [ht,ite_eq_right (by decide : Task.auxiliary ≠ .decode)]
  exact List.mem_finRange i

variable {A K s d : ℕ}

theorem replay_only_subtree (M : ComparisonModel A K s d) (hA : 90≤A) (hK : 16≤K)
    (hdy : K=2^s) (hcut : A^2≤K) :
    ∀ (k n : ℕ) (cfg : Config (s*A) d) (live : Live A K s d n cfg)
      (hDepth : n+(k+1)+1=K/2) (_ht : cfg.task=.auxiliary)
      (h : History (s*A) d) (ω ω' : ReplayTape (s*A) d),
      (∀ t ∈ subtreeTape (Precision.q A K) (Precision.bits A K s) (k+1) cfg, ω (.inl t)=ω' (.inl t)) →
      replayNormalized M hA hK hdy hcut (k+1) n cfg live hDepth h ω =
        replayNormalized M hA hK hdy hcut (k+1) n cfg live hDepth h ω'
  | 0,n,cfg,live,hDepth,ht,h,ω,ω',he => by
    have hShift := he _ (parent_mem _ _ 0 ht _ (Or.inl rfl))
    have hGain := he _ (parent_mem _ _ 0 ht _ (Or.inr rfl))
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
    rw [shift_at_zero _ _ hp,shift_at_zero _ _ hp,hShift,hGain]
  | k+1,n,cfg,live,hDepth,ht,h,ω,ω',he => by
    have hd : n+1<K/2 := by omega
    have hShift := he _ (parent_mem _ _ (k+1) ht _ (Or.inl rfl))
    have hGain := he _ (parent_mem _ _ (k+1) ht _ (Or.inr rfl))
    rw [replay_node,replay_node]
    have href : referenceProjection (Precision.q A K) (k+1) cfg
        (packingWithFirst (ω (.inl (cfg.path,.shift)),replayRef M hA hK hdy hcut (k+1) n live hDepth h ω)) =
      referenceProjection (Precision.q A K) (k+1) cfg
        (packingWithFirst (ω' (.inl (cfg.path,.shift)),replayRef M hA hK hdy hcut (k+1) n live hDepth h ω')) := by
      rw [hShift]
      apply reference_ignores_inactive
      intro i hz
      simp only [replayRef,ite_eq_right hz]
      exact replay_only_subtree M hA hK hdy hcut k (n+1) (refTarget (liveDistinct live).1 i)
        (Live.reference live (cfg.row.refs.get i).1 (refTarget_is_refer (liveDistinct live).1 i) hd) (by omega)
        (ref_task (liveDistinct live).1 i) (referenceHistory (cfg.row.refs.get i).1 h) ω ω'
        (fun t hj => he t (reference_mem _ _ (k+1) (liveDistinct live).1 i hz hj))
    rw [href,hGain]
    congr 2
    funext i
    exact replay_only_subtree M hA hK hdy hcut k (n+1) (outTarget (A:=A) (K:=K) cfg i)
      (Live.output live 0 0 i hd) (by omega) (show (outTarget (A:=A) (K:=K) cfg i).task=.auxiliary from ht)
      _ ω ω' (fun t hj => he t (output_mem (A:=A) (K:=K) (k+1) ht i hj))

end
end ColdStartV13.VisitReplaySupport
