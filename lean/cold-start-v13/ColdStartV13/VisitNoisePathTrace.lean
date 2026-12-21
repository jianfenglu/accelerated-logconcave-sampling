import ColdStartV13.VisitDistinctReferences
import ColdStartV13.VisitGaussianSupply

/-!
# Collision-free Gaussian visit paths

The internal-node pass follows the value controller's same active
references, same shifted table, and same physical/decoder outputs.
Visited paths are distinct across all recursively generated calls.
Reference address reuse *across* calls does not repeat a Gaussian
address because the full ancestry is retained.
-/ 

namespace ColdStartV13.VisitNoisePathTrace

open VisitController VisitGrid VisitScales VisitDistinctReferences VisitGaussianSupply
open MeasureTheory ProbabilityTheory

noncomputable section

def referenceEntries {p d : ℕ} (cfg : Config p d) : List (Edge p × Option (Config p d)) :=
  (activeRefs cfg.row).map (fun a => (.reference a.1,referCfg cfg a.1))

def outputClocks (p : ℕ) (t : Task) : List (Clock p) :=
  if t = .decode then [0] else List.finRange ((2^p)^2+1)

def generatedTable {p d : ℕ} (q L : ℝ) (gradient : Vec d → Vec d) (noise : Noise p d)
    (k : ℕ) (cfg : Config p d) : Cube p → Stored p d :=
  let G := readGain noise cfg
  let ρ := R q (cfg.row.radius*cfg.row.speed)
  let σ := ForceTree.noiseVariance (outputWeight p) k
  let refs := (activeRefs cfg.row).map fun aw =>
    (aw.2, ((referCfg cfg aw.1).map fun x => visit q L gradient noise k x).getD (bad d))
  let S := accumulate refs +
    (cfg.row.radius * Real.sqrt ((VisitShift.endpoint ρ)^2 - σ * (shiftNorm cfg.scope cfg.row)^2)) •
      noise cfg.path .shift
  gridRows q L cfg S G

def childEntries {p d : ℕ} (q L : ℝ) (gradient : Vec d → Vec d) (noise : Noise p d)
    (k : ℕ) (cfg : Config p d) : List (Edge p × Option (Config p d)) :=
  referenceEntries cfg ++
    (outputClocks p cfg.task).map (fun i => (.output i.val,some (outputCfg cfg
      (generatedTable q L gradient noise k cfg) i)))

theorem children_distinct {p d : ℕ} (q L : ℝ) (gradient : Vec d → Vec d) (noise : Noise p d)
    (k : ℕ) (cfg : Config p d) (h : DistinctConfig cfg) :
    ((childEntries q L gradient noise k cfg).map Prod.fst).Nodup := by
  unfold childEntries
  rw [List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · have h' := (activeRefs_distinct cfg.row h.1).map
      (show Function.Injective (Edge.reference (p:=p)) from fun _ _ h => Edge.reference.inj h)
    simpa [referenceEntries,List.map_map,Function.comp_def] using h'
  · rw [List.map_map]
    apply List.Nodup.map
    · intro i j h
      exact Fin.ext (Edge.output.inj h)
    · by_cases hd : cfg.task = .decode
      · simp [outputClocks,hd]
      · simp only [outputClocks,hd,ite_false]; exact List.nodup_finRange _
  · intro e he f hf hef
    rw [List.map_map] at hf
    simp only [referenceEntries,List.map_map] at he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    cases hef

theorem children_properties {p d : ℕ} (q L : ℝ) (gradient : Vec d → Vec d) (noise : Noise p d)
    (k : ℕ) (cfg : Config p d) (hG : Good cfg) (hD : DistinctConfig cfg)
    (e : Edge p) (c : Config p d) (h : (e,some c) ∈ childEntries q L gradient noise k cfg) :
    Good c ∧ DistinctConfig c ∧ c.path = e::cfg.path := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a,_,ha⟩ := List.mem_map.mp h
    have href : referCfg cfg a.1 = some c := congrArg Prod.snd ha
    have he : Edge.reference a.1 = e := congrArg Prod.fst ha
    subst e
    refine ⟨(referCfg_good hG href).1,referDistinct hD href,?_⟩
    unfold referCfg at href
    cases hh : cfg.scope.getRow a.1 with
    | none => simp [hh] at href
    | some row =>
      simp only [hh,Option.map_some,Option.some.injEq] at href
      subst c
      rfl
  · obtain ⟨i,_,he⟩ := List.mem_map.mp h
    have hc : outputCfg cfg (generatedTable q L gradient noise k cfg) i = c :=
      Option.some.inj (congrArg Prod.snd he)
    have hp : Edge.output i.val = e := congrArg Prod.fst he
    subst c e
    unfold generatedTable
    exact ⟨output_good _ _ _ _ _ hG _,outputDistinct _ _ _ _ _ hG.1.1 hD _,rfl⟩

def internalConfigs {p d : ℕ} (q L : ℝ) (gradient : Vec d → Vec d) (noise : Noise p d) :
    ℕ → Config p d → List (Config p d)
  | 0,_ => []
  | k+1,cfg => cfg :: (childEntries q L gradient noise k cfg).flatMap (fun (_,next) =>
      (next.map (internalConfigs q L gradient noise k)).getD [])

private theorem descendants_suffix {p d : ℕ} (q L : ℝ) (gradient : Vec d → Vec d) (noise : Noise p d)
    (k : ℕ) (cfg : Config p d) (hG : Good cfg) (hD : DistinctConfig cfg)
    (c : Config p d) (h : c ∈ internalConfigs q L gradient noise k cfg) :
    ∃ head : List (Edge p), c.path = head++cfg.path := by
  induction k generalizing cfg c with
  | zero => simp [internalConfigs] at h
  | succ k ih =>
    rw [internalConfigs,List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[],rfl⟩
    · obtain ⟨⟨edge,o⟩,ho,hc⟩ := List.mem_flatMap.mp h
      cases o with
      | none => simp at hc
      | some y =>
        have hy := children_properties q L gradient noise k cfg hG hD edge y ho
        obtain ⟨xs,hxs⟩ := ih y hy.1 hy.2.1 c hc
        refine ⟨xs++[edge],?_⟩
        rw [hxs,hy.2.2,List.append_assoc]
        rfl

private theorem child_paths_disjoint {p : ℕ} {x y : Edge p} (hxy : x ≠ y)
    (as bs suffix : List (Edge p)) :
    as++(x::suffix) ≠ bs++(y::suffix) := by
  intro h
  change as++([x]++suffix) = bs++([y]++suffix) at h
  simp only [← List.append_assoc] at h
  have he := congrArg List.getLast? (List.append_cancel_right h)
  simp at he
  exact hxy he

theorem visit_paths_distinct {p d : ℕ} (q L : ℝ) (gradient : Vec d → Vec d) (noise : Noise p d)
    (k : ℕ) (cfg : Config p d) (hG : Good cfg) (hD : DistinctConfig cfg) :
    ((internalConfigs q L gradient noise k cfg).map Config.path).Nodup := by
  induction k generalizing cfg with
  | zero => simp [internalConfigs]
  | succ k ih =>
    let C := childEntries q L gradient noise k cfg
    let sub := fun u : Edge p × Option (Config p d) =>
      ((u.2.map (internalConfigs q L gradient noise k)).getD []).map Config.path
    change ((cfg::C.flatMap (fun u => (u.2.map (internalConfigs q L gradient noise k)).getD [])).map Config.path).Nodup
    rw [List.map_cons,List.map_flatMap,List.nodup_cons]
    change cfg.path ∉ C.flatMap sub ∧ (C.flatMap sub).Nodup
    have hs (u : Edge p × Option (Config p d)) (hu : u ∈ C) (xs : List (Edge p)) (hx : xs ∈ sub u) :
        ∃ as, xs = as++u.1::cfg.path := by
      rcases u with ⟨e,o⟩
      cases o with
      | none => simp [sub] at hx
      | some c =>
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        have hc := children_properties q L gradient noise k cfg hG hD e c hu
        obtain ⟨as,ha⟩ := descendants_suffix q L gradient noise k c hc.1 hc.2.1 y hy
        exact ⟨as,ha.trans (by rw [hc.2.2])⟩
    constructor
    · intro h
      obtain ⟨u,hu,hx⟩ := List.mem_flatMap.mp h
      obtain ⟨xs,hxs⟩ := hs u hu _ hx
      have hn := congrArg List.length hxs
      simp only [List.length_append,List.length_cons] at hn
      omega
    · apply List.nodup_flatMap.mpr
      refine ⟨?_,?_⟩
      · intro u hu
        rcases u with ⟨e,o⟩
        cases o with
        | none => simp [sub]
        | some c =>
          have hc := children_properties q L gradient noise k cfg hG hD e c hu
          exact ih c hc.1 hc.2.1
      · have hC := children_distinct q L gradient noise k cfg hD
        rw [List.Nodup,List.pairwise_map] at hC
        rw [List.pairwise_iff_forall_sublist] at hC ⊢
        intro a b ab
        have ha : a ∈ C := ab.subset (by simp)
        have hb : b ∈ C := ab.subset (by simp)
        intro path hp₁ hp₂
        obtain ⟨as,hh⟩ := hs a ha path hp₁
        obtain ⟨bs,hb'⟩ := hs b hb path hp₂
        exact (child_paths_disjoint (hC ab) as bs cfg.path) (hh.symm.trans hb')

def physicalInternalConfigs {p d : ℕ} (q L : ℝ) (gradient : Vec d → Vec d) (noise : Noise p d)
    (k : ℕ) (X Z : Vec d) : List (Config p d) :=
  (rootIndices p).flatMap (fun i => internalConfigs q L gradient noise k (initialCfg .physical X Z i))

theorem physical_paths_distinct {p d : ℕ} (q L : ℝ) (gradient : Vec d → Vec d) (noise : Noise p d)
    (k : ℕ) (X Z : Vec d) :
    ((physicalInternalConfigs q L gradient noise k X Z).map Config.path).Nodup := by
  unfold physicalInternalConfigs
  rw [List.map_flatMap]
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    exact visit_paths_distinct q L gradient noise k _ (initialCfg_good X Z _ i) (initialDistinct X Z _ i)
  · apply ((List.nodup_finRange _).filter _).imp
    intro i j hne r hr hr'
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hr'
    obtain ⟨as,ha⟩ := descendants_suffix q L gradient noise k _ (initialCfg_good X Z _ i)
      (initialDistinct X Z _ i) u hu
    obtain ⟨bs,hb⟩ := descendants_suffix q L gradient noise k _ (initialCfg_good X Z _ j)
      (initialDistinct X Z _ j) v hv
    have hh : Edge.root (p:=p) i.val ≠ Edge.root j.val := fun h => hne (Fin.ext (Edge.root.inj h))
    apply child_paths_disjoint hh as bs []
    exact ha.symm.trans (he.symm.trans hb)

def requestRoles (task : Task) : List NoiseRole :=
  if task = .auxiliary then [.auxiliary,.shift] else [.shift]

def requests {p d : ℕ} (cs : List (Config p d)) : List (List (Edge p) × NoiseRole) :=
  cs.flatMap (fun c => (requestRoles c.task).map fun role => (c.path,role))

/-- Each fresh Gaussian-vector acquisition in cacheStep/chargedStep has
one of these labels. A physical gain is a cache read, not a new draw. -/
theorem requests_distinct {p d : ℕ} (cs : List (Config p d))
    (h : (cs.map Config.path).Nodup) : (requests cs).Nodup := by
  unfold requests
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro c _
    apply List.Nodup.map
    · exact fun _ _ h => congrArg Prod.snd h
    · by_cases h : c.task = .auxiliary <;> simp [requestRoles,h]
  · rw [List.Nodup,List.pairwise_map] at h
    exact h.imp (fun hneq path hp₁ hp₂ => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp₁
      obtain ⟨b,_,he⟩ := List.mem_map.mp hp₂
      exact hneq (congrArg Prod.fst he).symm)

theorem physicalRequests_distinct {p d : ℕ} (q L : ℝ) (gradient : Vec d → Vec d) (noise : Noise p d)
    (k : ℕ) (X Z : Vec d) :
    (requests (physicalInternalConfigs q L gradient noise k X Z)).Nodup :=
  requests_distinct _ (physical_paths_distinct _ _ _ _ _ _ _)

theorem decoderRequests_distinct {p d : ℕ} (q L : ℝ) (gradient : Vec d → Vec d) (noise : Noise p d)
    (k : ℕ) (X Z : Vec d) :
    (requests (internalConfigs q L gradient noise k (initialCfg .decode X Z (firstRoot p)))).Nodup :=
  requests_distinct _ (visit_paths_distinct _ _ _ _ _ _ (initialCfg_good _ _ _ _) (initialDistinct _ _ _ _))

def physicalRequestedAddress {p d : ℕ} (t : ℕ)
    (a : (List (Edge p) × NoiseRole) × Fin d) : Address d :=
  .inr (⟨p,.physicalVisit t a.1.1 a.1.2⟩,a.2)

theorem physicalRequestedAddress_injective {p d : ℕ} (t : ℕ) :
    Function.Injective (physicalRequestedAddress (p:=p) (d:=d) t) := by
  intro a b hab
  have h := Sum.inr.inj hab
  have htag : VectorTag.physicalVisit (p:=p) t a.1.1 a.1.2 =
      VectorTag.physicalVisit (p:=p) t b.1.1 b.1.2 :=
    eq_of_heq ((Sigma.mk.inj_iff (β:=fun p => VectorTag p)).mp (congrArg Prod.fst h)).2
  have hs := VectorTag.physicalVisit.inj htag
  have hc : a.2 = b.2 := congrArg (fun x : VectorAddress × Fin d => x.2) h
  exact Prod.ext (Prod.ext hs.2.1 hs.2.2) hc


end
end ColdStartV13.VisitNoisePathTrace
