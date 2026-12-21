import ColdStartV13.VisitGaussianFreshness

/-! The exact recursive tape partition at each source visit.
The current node and each child use the original request labels, not
new independent labels introduced by the comparison proof. -/
namespace ColdStartV13.VisitSubtreeTape

open ColdStartV13.VisitController ColdStartV13.VisitNoisePathTrace
open ColdStartV13.VisitDeterministicDraws ColdStartV13.VisitDistinctReferences
open ColdStartV13.VisitGaussianSupply
open MeasureTheory ProbabilityTheory

noncomputable section

abbrev Request (p : ℕ) := List (Edge p) × NoiseRole

def subtreeTape {p d : ℕ} (q L : ℝ) (k : ℕ) (cfg : Config p d) : List (Request p) :=
  requests (internalConfigs q L (0 : Vec d → Vec d) (fun _ _ => 0) k cfg)

def staticChildren {p d : ℕ} (q L : ℝ) (k : ℕ) (cfg : Config p d) :=
  childEntries q L (0 : Vec d → Vec d) (fun _ _ => 0) k cfg

def nodeTape {p d : ℕ} (cfg : Config p d) : List (Request p) := requests [cfg]

def childTape {p d : ℕ} (q L : ℝ) (k : ℕ) (entry : Edge p × Option (Config p d)) :
    List (Request p) :=
  (entry.2.map (subtreeTape q L k)).getD []

def partition {p d : ℕ} (q L : ℝ) (k : ℕ) (cfg : Config p d) : List (List (Request p)) :=
  nodeTape cfg :: (staticChildren q L k cfg).map (childTape q L k)

theorem tape_actual {p d : ℕ} (q L : ℝ) (k : ℕ) (cfg cfg' : Config p d)
    (h : eraseCfg cfg=eraseCfg cfg') (grad : Vec d → Vec d) (noise : Noise p d) :
    requests (internalConfigs q L grad noise k cfg')=subtreeTape q L k cfg := by
  unfold subtreeTape
  rw [← requests_erase,internalConfigs_erased q L grad (0 : Vec d→Vec d) noise
    (fun _ _=>0) k cfg' cfg h.symm,requests_erase]

theorem partition_flatten {p d : ℕ} (q L : ℝ) (k : ℕ) (cfg : Config p d) :
    (partition q L k cfg).flatten=subtreeTape q L (k+1) cfg := by
  unfold partition subtreeTape staticChildren childTape nodeTape
  rw [internalConfigs]
  simp only [requests,List.flatten_cons,List.flatMap_cons,List.flatMap_assoc,
    List.flatMap_nil,List.append_nil]
  congr 1
  apply List.flatMap_congr
  intro entry _
  cases entry.2 <;> rfl

theorem partition_nodup {p d : ℕ} (q L : ℝ) (k : ℕ) (cfg : Config p d)
    (hG : Good cfg) (hD : DistinctConfig cfg) : ((partition q L k cfg).flatten).Nodup := by
  rw [partition_flatten]
  exact requests_distinct _ (visit_paths_distinct _ _ _ _ _ _ hG hD)

abbrev Block {α : Type*} (blocks : List (List α)) := Fin blocks.length
abbrev BlockSlot {α : Type*} (blocks : List (List α)) (b : Block blocks) :=
  Fin (blocks.get b).length

def blockLabel {α : Type*} (blocks : List (List α)) (b : Block blocks)
    (i : BlockSlot blocks b) : α := (blocks.get b).get i

theorem blockLabel_injective {α : Type*} {blocks : List (List α)} (h : blocks.flatten.Nodup) :
    Function.Injective (Sigma.uncurry (blockLabel blocks)) := by
  have hh := List.nodup_flatten.mp h
  intro a b hab
  rcases a with ⟨i,u⟩
  rcases b with ⟨j,v⟩
  change (blocks.get i).get u=(blocks.get j).get v at hab
  rcases lt_trichotomy i j with hij|rfl|hji
  · have hz := (List.pairwise_iff_get.mp hh.2) i j hij
    exact (hz (List.get_mem _ u) (hab.symm ▸ List.get_mem _ v)).elim
  · exact congrArg (Sigma.mk i) ((hh.1 _ (List.get_mem _ _)).injective_get hab)
  · have hz := (List.pairwise_iff_get.mp hh.2) j i hji
    exact (hz (List.get_mem _ v) (hab ▸ List.get_mem _ u)).elim

/-- The entire grouped tape pushforward, not simply pairwise
independence. Primitive Gaussian labels still refer to the original
countable realization. -/
theorem grouped_gaussian_law {d : ℕ} {I : Type*} [Fintype I] {J : I→Type*} [∀ i,Fintype (J i)]
    (addr : ∀ i, J i→Address d) (h : Function.Injective (Sigma.uncurry addr)) :
    HasLaw (fun (ω : Realization d) i j => ω (addr i j))
      (Measure.pi (fun i : I => Measure.pi (fun _ : J i => gaussianReal 0 1))) (baseMeasure d) := by
  have hflat := indexed_cylinder_gaussian (Sigma.uncurry addr) h
  let e := MeasurableEquiv.piCurry (fun (i : I) (_ : J i) => ℝ)
  let g := gaussianReal 0 1
  refine ⟨e.measurable.comp_aemeasurable hflat.aemeasurable,?_⟩
  change (baseMeasure d).map (e ∘ (fun ω i => ω (Sigma.uncurry addr i))) = _
  rw [← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hflat.aemeasurable,hflat.map_eq]
  simpa only [Measure.infinitePi_eq_pi] using
    (Measure.infinitePi_map_piCurry (ι:=I) (κ:=J) (fun _ _ => g))

/-- The exact parent/child partition of a physical step is mutually
independent under the actual vector-tag tape (including references). -/
theorem partition_gaussian {p d : ℕ} (address : Request p × Fin d → Address d)
    (hAddress : Function.Injective address) (q L : ℝ) (k : ℕ) (cfg : Config p d)
    (hG : Good cfg) (hD : DistinctConfig cfg) :
    let blocks := partition q L k cfg
    HasLaw (fun (ω : Realization d) (b : Block blocks) (j : BlockSlot blocks b × Fin d) =>
      ω (address (blockLabel blocks b j.1,j.2)))
      (Measure.pi (fun b : Block blocks =>
        Measure.pi (fun _ : BlockSlot blocks b × Fin d => gaussianReal 0 1))) (baseMeasure d) := by
  intro blocks
  apply grouped_gaussian_law
  have hNd : blocks.flatten.Nodup := partition_nodup q L k cfg hG hD
  rintro ⟨i,u,c⟩ ⟨j,v,ℓ⟩ hp
  have he := hAddress hp
  have hm : blockLabel blocks i u = blockLabel blocks j v := congrArg Prod.fst he
  have hblk : (⟨i,u⟩ : Σ b : Block blocks, BlockSlot blocks b) = ⟨j,v⟩ :=
    blockLabel_injective hNd hm
  have hi : i=j := congrArg Sigma.fst hblk
  subst j
  have hslot : u=v := eq_of_heq ((Sigma.mk.inj_iff).mp hblk).2
  exact congrArg (Sigma.mk i) (Prod.ext hslot (congrArg (fun t : Request p × Fin d => t.2) he))


theorem physical_partition_gaussian {p d : ℕ} (t : ℕ) (q L : ℝ) (k : ℕ) (cfg : Config p d)
    (hG : Good cfg) (hD : DistinctConfig cfg) :
    let blocks := partition q L k cfg
    HasLaw (fun (ω : Realization d) (b : Block blocks) (j : BlockSlot blocks b × Fin d) =>
      ω (physicalRequestedAddress t (blockLabel blocks b j.1,j.2)))
      (Measure.pi (fun b : Block blocks =>
        Measure.pi (fun _ : BlockSlot blocks b × Fin d => gaussianReal 0 1))) (baseMeasure d) :=
  partition_gaussian _ (physicalRequestedAddress_injective t) q L k cfg hG hD

def decoderRequestedAddress {p d : ℕ} (a : Request p × Fin d) : Address d :=
  .inr (⟨p,.decoderVisit a.1.1 a.1.2⟩,a.2)

theorem decoderRequestedAddress_injective {p d : ℕ} :
    Function.Injective (decoderRequestedAddress (p:=p) (d:=d)) := by
  intro a b hab
  have h := Sum.inr.inj hab
  have htag : VectorTag.decoderVisit (p:=p) a.1.1 a.1.2 =
      VectorTag.decoderVisit (p:=p) b.1.1 b.1.2 :=
    eq_of_heq ((Sigma.mk.inj_iff (β:=fun p => VectorTag p)).mp (congrArg Prod.fst h)).2
  have hs := VectorTag.decoderVisit.inj htag
  exact Prod.ext (Prod.ext hs.1 hs.2) (congrArg (fun t : VectorAddress × Fin d => t.2) h)

theorem decoder_partition_gaussian {p d : ℕ} (q L : ℝ) (k : ℕ) (cfg : Config p d)
    (hG : Good cfg) (hD : DistinctConfig cfg) :
    let blocks := partition q L k cfg
    HasLaw (fun (ω : Realization d) (b : Block blocks) (j : BlockSlot blocks b × Fin d) =>
      ω (decoderRequestedAddress (blockLabel blocks b j.1,j.2)))
      (Measure.pi (fun b : Block blocks =>
        Measure.pi (fun _ : BlockSlot blocks b × Fin d => gaussianReal 0 1))) (baseMeasure d) :=
  partition_gaussian _ decoderRequestedAddress_injective q L k cfg hG hD


theorem partition_by_role {p d : ℕ} (q L : ℝ) (k : ℕ) (cfg : Config p d) :
    partition q L k cfg =
      nodeTape cfg ::
      ((activeRefs cfg.row).map fun a => (referCfg cfg a.1).map (subtreeTape q L k) |>.getD []) ++
      ((outputClocks p cfg.task).map fun i =>
        subtreeTape q L k (outputCfg cfg (generatedTable q L (0 : Vec d→Vec d) (fun _ _ => 0) k cfg) i)) := by
  simp only [partition,staticChildren,childEntries,referenceEntries,List.map_append,List.map_map]
  rfl

/-- Fresh grouped child primitives retained in a joint law with any
measurable processing of a disjoint past address family. -/
theorem grouped_gaussian_with_history {d : ℕ} {B I H : Type*} [Fintype B] [Fintype I]
    [MeasurableSpace H] {J : I→Type*} [∀ i,Fintype (J i)]
    (past : B→Address d) (addr : ∀ i, J i→Address d)
    (hAddr : Function.Injective (Sigma.uncurry addr))
    (hFresh : ∀ b j, past b ≠ Sigma.uncurry addr j)
    (state : (B→ℝ)→H) (hState : Measurable state) :
    let readPast := fun ω : Realization d => state (fun b => ω (past b))
    let readFresh := fun (ω : Realization d) i j => ω (addr i j)
    (baseMeasure d).map (fun ω => (readPast ω,readFresh ω)) =
      ((baseMeasure d).map readPast).prod
        (Measure.pi (fun i : I => Measure.pi (fun _ : J i => gaussianReal 0 1))) := by
  intro readPast readFresh
  let curry := MeasurableEquiv.piCurry (fun (i : I) (_ : J i) => ℝ)
  have h := ColdStartV13.VisitGaussianFreshness.addressGroups_after_maps past (Sigma.uncurry addr)
    hFresh state curry hState curry.measurable
  have hP : AEMeasurable readPast (baseMeasure d) :=
    (hState.comp (Measurable.of_eval (fun b => measurable_pi_apply (past b)))).aemeasurable
  have hF := grouped_gaussian_law addr hAddr
  have hj := h.map_prod_eq_prod_map_map hP hF.aemeasurable
  change (baseMeasure d).map (fun ω => (readPast ω,readFresh ω)) =
    ((baseMeasure d).map readPast).prod ((baseMeasure d).map readFresh) at hj
  rwa [hF.map_eq] at hj

end
end ColdStartV13.VisitSubtreeTape
