import ColdStartV13.VisitGaussianOffTreeRequestLayout

open private ColdStartV13.VisitGaussianOffTreeRequestLayout.map_flat_congr
  from ColdStartV13.VisitGaussianOffTreeRequestLayout
namespace ColdStartV13.VisitGaussianNativeAllCalls
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitNoisePathTrace
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitDistinctReferences
noncomputable section

private def key {p d : ℕ} (a : Edge p × Option (Config p d)) : Edge p × Option (Layout p) :=
  (a.1,a.2.map layout)

private theorem entries {p d : ℕ} (q L : ℝ) (g g' : Vec d→Vec d)
    (N N' : Noise p d) (k k' : ℕ) {s s' : Config p d} (h : layout s=layout s') :
    (childEntries q L g N k s).map key=(childEntries q L g' N' k' s').map key := by
  have hTask : s.task=s'.task := congrArg Layout.task h
  obtain ⟨S,G,hg⟩ : ∃ S G, generatedTable q L g N k s=gridRows q L s S G := by
    unfold generatedTable;exact ⟨_,_,rfl⟩
  obtain ⟨S',G',hg'⟩ : ∃ S G, generatedTable q L g' N' k' s'=gridRows q L s' S G := by
    unfold generatedTable;exact ⟨_,_,rfl⟩
  simp only [childEntries,referenceEntries,List.map_append,List.map_map,
    VisitGaussianOffTreeLayout.active h,hTask,hg,hg']
  congr 1
  · apply List.map_congr_left
    intro a _
    change (Edge.reference a.1,(referCfg s a.1).map layout) =
      (Edge.reference a.1,(referCfg s' a.1).map layout)
    rw [VisitGaussianOffTreeLayout.reference h]
  · apply List.map_congr_left
    intro i _
    change (Edge.output i.val,some (layout (outputCfg s (gridRows q L s S G) i))) =
      (Edge.output i.val,some (layout (outputCfg s' (gridRows q L s' S' G') i)))
    rw [VisitGaussianOffTreeLayout.output q L h S G S' G' i]

/-- Every actual call, including terminal ones that draw no private
packet. The rank is the actual number remaining, not creator depth. -/
def calls {p d : ℕ} (q L : ℝ) (g : Vec d→Vec d) (N : Noise p d) :
    ℕ→Config p d→List (ℕ×Config p d)
  | 0,s => [(0,s)]
  | k+1,s => (k+1,s)::(childEntries q L g N k s).flatMap
      (fun c=>(c.2.map (calls q L g N k)).getD [])

/-- Reusing the existing native distinct-path theorem is legitimate:
adding terminal labels is exactly the one-level-more internal layout.
The numerical calculation is not advanced; only the layout is reused. -/
theorem layouts {p d : ℕ} (q L : ℝ) (g g' : Vec d→Vec d) (N N' : Noise p d)
    (k : ℕ) {s s' : Config p d} (hs : layout s=layout s') :
    (calls q L g N k s).map (layout ∘ Prod.snd)=
      (internalConfigs q L g' N' (k+1) s').map layout := by
  induction k generalizing s s' with
  | zero =>
    rw [calls,internalConfigs]
    have hTail : (childEntries q L g' N' 0 s').flatMap
        (fun c=>(c.2.map (internalConfigs q L g' N' 0)).getD [])=[] := by
      apply List.flatMap_eq_nil_iff.mpr
      rintro ⟨a,o⟩ _
      cases o <;> rfl
    rw [hTail]
    simp only [List.map_cons,List.map_nil,Function.comp_apply,hs]
  | succ k ih =>
    rw [calls,internalConfigs]
    simp only [List.map_cons,List.map_flatMap,Function.comp_apply,hs]
    congr 1
    apply ColdStartV13.VisitGaussianOffTreeRequestLayout.map_flat_congr key _ _
      (entries q L g g' N N' k (k+1) hs)
    intro a _ b _ h
    rcases a with ⟨a,av⟩
    rcases b with ⟨b,bv⟩
    have he := congrArg Prod.snd h
    cases av <;> cases bv
    · rfl
    · simp [key] at he
    · simp [key] at he
    · exact ih (Option.some.inj he)

theorem path_nodup {p d : ℕ} (q L : ℝ) (g : Vec d→Vec d) (N : Noise p d)
    (k : ℕ) (s : Config p d) (good : Good s) (distinct : DistinctConfig s) :
    ((calls q L g N k s).map (Config.path ∘ Prod.snd)).Nodup := by
  have h := congrArg (List.map Layout.path) (layouts q L g g N N k (s:=s) (s':=s) rfl)
  simp only [List.map_map] at h
  change (calls q L g N k s).map (Config.path ∘ Prod.snd)
    = (internalConfigs q L g N (k+1) s).map Config.path at h
  rw [h]
  exact visit_paths_distinct q L g N (k+1) s good distinct

/-- The weight rank at a terminal reached by references is still the
current visit rank because every native child added one path edge. -/
theorem visit_rank {p d : ℕ} (q L : ℝ) (g : Vec d→Vec d) (N : Noise p d)
    (k : ℕ) (s : Config p d) (good : Good s) (distinct : DistinctConfig s)
    (j : ℕ) (x : Config p d) (h : (j,x)∈calls q L g N k s) :
    j+x.path.length=k+s.path.length := by
  induction k generalizing s j x with
  | zero =>
    change (j,x)∈[(0,s)] at h
    cases List.mem_singleton.mp h
    rfl
  | succ k ih =>
    rw [calls,List.mem_cons] at h
    rcases h with h | h
    · cases h
      rfl
    · obtain ⟨⟨edge,c⟩,hc,h⟩:=List.mem_flatMap.mp h
      cases c with
      | none => simp at h
      | some c =>
        obtain ⟨gC,dC,hPath⟩:=children_properties q L g N k s good distinct edge c hc
        have hp := ih c gC dC j x h
        rw [hPath,List.length_cons] at hp
        omega

end
end ColdStartV13.VisitGaussianNativeAllCalls
#print axioms ColdStartV13.VisitGaussianNativeAllCalls.layouts
#print axioms ColdStartV13.VisitGaussianNativeAllCalls.path_nodup
#print axioms ColdStartV13.VisitGaussianNativeAllCalls.visit_rank
