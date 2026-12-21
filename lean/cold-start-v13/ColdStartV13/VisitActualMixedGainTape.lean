import ColdStartV13.VisitReducedArrayGainGeometry
import ColdStartV13.VisitFiniteGaussianLaw

/-! The mixed tape uses actual physical base tags for the original rows
and actual fresh auxiliary-visit tags for the W rows. -/
namespace ColdStartV13.VisitActualMixedGainTape
open MeasureTheory ProbabilityTheory WithLp
open VisitArrayConditioning VisitController VisitGaussianSupply
open VisitProjectionWeights VisitReducedInitialRow VisitReducedArrayGainGeometry
open VisitSpareRead VisitSpareAttenuation VisitRankOneGaussian
open VisitReducedSpareLaw VisitSubarrayCoordinates VisitSparePhysical
noncomputable section

def mixedPrefixTag {p baseCount nw : ℕ} (time : ℕ)
    (paths : Fin nw → List (Edge p)) : Fin (baseCount+nw) → VectorTag p :=
  Fin.addCases
    (fun i : Fin baseCount => .physicalBase time i.val)
    (fun i => .physicalVisit time (paths i) .auxiliary)

def mixedTag {p baseCount nw : ℕ} (time : ℕ)
    (paths : Fin nw → List (Edge p)) : Fin (baseCount+nw+1) → VectorTag p :=
  Fin.snoc (mixedPrefixTag time paths) (.physicalBase time baseCount)

theorem mixedPrefixTag_injective {p baseCount nw : ℕ} (time : ℕ)
    (paths : Fin nw → List (Edge p)) (hpaths : Function.Injective paths) :
    Function.Injective (mixedPrefixTag (baseCount:=baseCount) time paths) := by
  intro i j h
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp [mixedPrefixTag] at h
      exact congrArg (Fin.castAdd nw) (Fin.ext h)
    | right j => simp [mixedPrefixTag] at h
  | right i =>
    induction j using Fin.addCases with
    | left j => simp [mixedPrefixTag] at h
    | right j =>
      simp [mixedPrefixTag] at h
      exact congrArg (Fin.natAdd baseCount) (hpaths h)

theorem spare_not_prefix {p baseCount nw : ℕ} (time : ℕ)
    (paths : Fin nw → List (Edge p)) (i : Fin (baseCount+nw)) :
    mixedPrefixTag time paths i ≠ .physicalBase time baseCount := by
  induction i using Fin.addCases with
  | left i => simpa [mixedPrefixTag] using (Nat.ne_of_lt i.isLt)
  | right i => simp [mixedPrefixTag]

theorem mixedTag_injective {p baseCount nw : ℕ} (time : ℕ)
    (paths : Fin nw → List (Edge p)) (hpaths : Function.Injective paths) :
    Function.Injective (mixedTag (baseCount:=baseCount) time paths) := by
  intro i j h
  refine Fin.lastCases ?_ (fun i => ?_) i h
  · intro h
    refine Fin.lastCases (fun _ => rfl) (fun j => ?_) j h
    intro h
    exact False.elim (spare_not_prefix time paths j
      (by simpa only [mixedTag, Fin.snoc_last, Fin.snoc_castSucc] using h.symm))
  · intro h
    refine Fin.lastCases ?_ (fun j => ?_) j h
    · intro h
      exact False.elim (spare_not_prefix time paths i
        (by simpa only [mixedTag, Fin.snoc_last, Fin.snoc_castSucc] using h))
    · intro h
      exact congrArg Fin.castSucc (mixedPrefixTag_injective time paths hpaths
        (by simpa only [mixedTag, Fin.snoc_castSucc] using h))

def taggedArray {p n d : ℕ} (tags : Fin n → VectorTag p) (ω : Realization d) :
    ArraySpace n d :=
  toLp 2 fun ij : Fin n × Fin d => readVector ω (tags ij.1) ij.2

theorem taggedArray_measurable {p n d : ℕ} (tags : Fin n → VectorTag p) :
    Measurable (taggedArray (d:=d) tags) := by
  unfold taggedArray readVector
  apply Measurable.comp (by fun_prop)
  exact measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem taggedArray_standard {p n d : ℕ} (tags : Fin n → VectorTag p)
    (hTags : Function.Injective tags) :
    HasLaw (taggedArray (d:=d) tags) (stdGaussian (ArraySpace n d)) (baseMeasure d) := by
  have h := indexed_cylinder_gaussian (d:=d)
    (fun ij : Fin n × Fin d => .inr (⟨p,tags ij.1⟩,ij.2)) (by
      intro i j he
      have hp := Sum.inr.inj he
      have hv := congrArg Prod.fst hp
      have hs := congrArg Prod.snd hp
      have ht : tags i.1 = tags j.1 :=
        eq_of_heq ((Sigma.mk.inj_iff (β:=fun p => VectorTag p)).mp hv).2
      exact Prod.ext (hTags ht) hs)
  refine ⟨(taggedArray_measurable tags).aemeasurable, ?_⟩
  have ht : Measurable (toLp 2 : (Fin n × Fin d → ℝ) → ArraySpace n d) := by fun_prop
  change (baseMeasure d).map (toLp 2 ∘ fun ω : Realization d =>
    fun ij : Fin n × Fin d => ω (.inr (⟨p,tags ij.1⟩,ij.2))) = _
  rw [← AEMeasurable.map_map_of_aemeasurable ht.aemeasurable h.aemeasurable,
    h.map_eq,map_pi_eq_stdGaussian]
theorem paddedRows_length (p H nw : ℕ) (g₁ g₂ : ℝ) :
    (paddedRows p H nw g₁ g₂).length = ((physicalWeights p H).length+1)+nw := by
  simp only [paddedRows, List.length_cons, List.length_append, List.length_map, List.length_replicate]

/-- Literal order: Z, original G tape, fresh auxiliary W tags, original spare. -/
def actualMixedTags {p nw : ℕ} (H time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw → List (Edge p))
    (i : Fin ((paddedRows p H nw g₁ g₂).length+1)) : VectorTag p :=
  mixedTag time paths (i.cast (congrArg (· + 1) (paddedRows_length p H nw g₁ g₂)))

theorem actualMixedTags_injective {p nw : ℕ} (H time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw → List (Edge p)) (hpaths : Function.Injective paths) :
    Function.Injective (actualMixedTags H time g₁ g₂ paths) := by
  intro i j h
  have h' := mixedTag_injective time paths hpaths h
  have hv := congrArg Fin.val h'
  exact Fin.ext hv

@[simp]
theorem mixedTag_physicalBase {p baseCount nw : ℕ} (time : ℕ)
    (paths : Fin nw → List (Edge p)) (j : Fin baseCount) :
    mixedTag time paths ((Fin.castAdd nw j).castSucc) = .physicalBase time j.val := by
  simp [mixedTag, mixedPrefixTag]

@[simp]
theorem mixedTag_actual_auxiliary {p baseCount nw : ℕ} (time : ℕ)
    (paths : Fin nw → List (Edge p)) (j : Fin nw) :
    mixedTag time paths ((Fin.natAdd baseCount j).castSucc) =
      .physicalVisit time (paths j) .auxiliary := by
  rw [mixedTag, Fin.snoc_castSucc, mixedPrefixTag]
  simp

@[simp]
theorem mixedTag_original_spare {p baseCount nw : ℕ} (time : ℕ)
    (paths : Fin nw → List (Edge p)) :
    mixedTag time paths (Fin.last (baseCount+nw)) = .physicalBase time baseCount := by
  simp [mixedTag]

theorem taggedArray_map_from_product {p d n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (μ : Measure (Space d)) [SFinite μ] (tags : Fin n → VectorTag p)
    (hTags : Function.Injective tags)
    (f : Space d × ArraySpace n d → Y) (hf : Measurable f) :
    (μ.prod (baseMeasure d)).map (fun z => f (z.1, taggedArray tags z.2)) =
      (μ.prod (stdGaussian (ArraySpace n d))).map f := by
  let g := Prod.map (id : Space d → Space d) (taggedArray (d:=d) tags)
  have hi := taggedArray_measurable (d:=d) tags
  have hg : Measurable g := measurable_id.prodMap hi
  have hmap : (μ.prod (baseMeasure d)).map g =
      μ.prod (stdGaussian (ArraySpace n d)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hi, Measure.map_id,
      (taggedArray_standard (d:=d) tags hTags).map_eq]
  change (μ.prod (baseMeasure d)).map (f ∘ g) = _
  rw [← Measure.map_map hf hg, hmap]

/-- Exactly the finite W slots in the executable physical request stream. -/
abbrev AuxiliarySlot (p d : ℕ) (q L : ℝ) (k : ℕ) :=
  {i : Fin (VisitFiniteGaussianLaw.physRequests p d q L k).length //
    ((VisitFiniteGaussianLaw.physRequests p d q L k).get i).2 = .auxiliary}

instance auxiliarySlotFintype (p d : ℕ) (q L : ℝ) (k : ℕ) :
    Fintype (AuxiliarySlot p d q L k) := Fintype.ofFinite _

def executableAuxPaths (p d : ℕ) (q L : ℝ) (k : ℕ) :
    Fin (Fintype.card (AuxiliarySlot p d q L k)) → List (Edge p) :=
  fun i =>
    let j := (Fintype.equivFin (AuxiliarySlot p d q L k)).symm i
    ((VisitFiniteGaussianLaw.physRequests p d q L k).get j.val).1

theorem executableAuxPaths_injective (p d : ℕ) (q L : ℝ) (k : ℕ) :
    Function.Injective (executableAuxPaths p d q L k) := by
  intro i j h
  let f := (Fintype.equivFin (AuxiliarySlot p d q L k)).symm
  apply f.injective
  apply Subtype.ext
  apply (VisitFiniteGaussianLaw.physRequests_nodup p d q L k).injective_get
  exact Prod.ext h ((f i).property.trans (f j).property.symm)

theorem executableAuxPaths_actual {p d : ℕ} (q L : ℝ) (k : ℕ) (gradient : Vec d → Vec d)
    (noise : Noise p d) (X Z : Vec d)
    (i : Fin (Fintype.card (AuxiliarySlot p d q L k))) :
    (executableAuxPaths p d q L k i, NoiseRole.auxiliary) ∈
      VisitNoisePathTrace.requests (VisitNoisePathTrace.physicalInternalConfigs q L gradient noise k X Z) := by
  rw [VisitFiniteGaussianLaw.physRequests_actual]
  let j := (Fintype.equivFin (AuxiliarySlot p d q L k)).symm i
  have h := List.get_mem (VisitFiniteGaussianLaw.physRequests p d q L k) j.val
  rw [show ((VisitFiniteGaussianLaw.physRequests p d q L k).get j.val) =
    (executableAuxPaths p d q L k i, NoiseRole.auxiliary) from Prod.ext rfl j.property] at h
  exact h
/-- End point and observed product law on the mixed physical-plus-fresh tape. -/
theorem actual_mixed_reduced_gain_law {grid d : ℕ}
    (H nw time : ℕ) (hgrid : 1 ≤ grid) (g₁ g₂ : ℝ)
    (paths : Fin nw → List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ)
    (hζ₀ : ∀ i, 0 ≤ ζ i) (hζ₁ : ∀ i, ζ i ≤ 1)
    {p : ℝ} (hp : 10 ≤ p) (P : Space d) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let tags := actualMixedTags H time g₁ g₂ paths
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let e := spareCompletion η
    let β := precisionGain p
    let j := Fin.last n
    let a := spareGain e j β
    let Q₁ := lift (d:=d) e
    let Q := lift (d:=d) (observedColumn e j β)
    (∀ ω : Realization d, Q₁.adjoint (replaceProjection Q₁ P (taggedArray tags ω)) = P) ∧
    a = √(β^2-∑ i,(η i)^2) / √(1-∑ i,(η i)^2) ∧
    (((baseMeasure d).prod (stdGaussian (Space d))).map
      (fun z => readAndComplement Q
        (attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) P
          (taggedArray tags z.1,z.2))) =
        ((stdGaussian (Space d)).map (gainRead β (√(1-β^2)) P)).prod
          ((stdGaussian (ArraySpace (n+1) d)).map (remainder Q))) := by
  intro n tags η e β j a Q₁ Q
  have hbase := paddedCoeff_mass grid H nw hgrid g₁ g₂
  have hη : ∑ i, (η i)^2 ≤ 1/128 :=
    (reduced_mass _ ζ hζ₀ hζ₁).trans hbase
  refine ⟨fun ω => reduced_enlarged_V1 _ ζ hbase hζ₀ hζ₁ P (taggedArray tags ω),
    reduced_enlarged_spare_gain_exact η hη β, ?_⟩
  let f := readAndComplement Q ∘ attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) P
  let g := Prod.map (taggedArray (d:=d) tags) (id : Space d → Space d)
  have hi := taggedArray_measurable (d:=d) tags
  have hg : Measurable g := hi.prodMap measurable_id
  have hf : Measurable f := by
    unfold f readAndComplement attenuateSample replaceProjection
    fun_prop
  have htags : Function.Injective tags := actualMixedTags_injective H time g₁ g₂ paths hpaths
  have hmap : ((baseMeasure d).prod (stdGaussian (Space d))).map g =
      (stdGaussian (ArraySpace (n+1) d)).prod (stdGaussian (Space d)) := by
    rw [← Measure.map_prod_map _ _ hi measurable_id, Measure.map_id,
      (taggedArray_standard (d:=d) tags htags).map_eq]
  change ((baseMeasure d).prod (stdGaussian (Space d))).map (f ∘ g) = _
  rw [← Measure.map_map hf hg, hmap]
  exact reduced_enlarged_spare_attenuation η hη hp P
theorem executableAuxPaths_complete {p d : ℕ} (q L : ℝ) (k : ℕ) (gradient : Vec d → Vec d)
    (noise : Noise p d) (X Z : Vec d) (path : List (Edge p))
    (hm : (path, NoiseRole.auxiliary) ∈
      VisitNoisePathTrace.requests (VisitNoisePathTrace.physicalInternalConfigs q L gradient noise k X Z)) :
    ∃ i, executableAuxPaths p d q L k i = path := by
  rw [VisitFiniteGaussianLaw.physRequests_actual] at hm
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hm
  let j' : AuxiliarySlot p d q L k := ⟨j,congrArg Prod.snd hj⟩
  refine ⟨Fintype.equivFin _ j',?_⟩
  unfold executableAuxPaths
  simp only [Equiv.symm_apply_apply]
  exact congrArg Prod.fst hj

theorem paddedCoeff_zero_aux {grid nw : ℕ} (H : ℕ) (g₁ g₂ : ℝ) (j : Fin nw) :
    paddedCoeff grid H nw g₁ g₂
      ((Fin.natAdd ((physicalWeights grid H).length + 1) j).cast
        (paddedRows_length grid H nw g₁ g₂).symm) = 0 := by
  let s := VisitOuterArithmetic.sampleLength (1/16) g₁ g₂
  let l := s :: (physicalWeights grid H).map (fun a => s*a.2)
  have hl : l.length = (physicalWeights grid H).length + 1 := by simp [l]
  change (l ++ List.replicate nw (0:ℝ))[((physicalWeights grid H).length+1)+j.val]'(by
    rw [List.length_append,hl,List.length_replicate]
    exact Nat.add_lt_add_left j.isLt _) = 0
  rw [List.getElem_append_right (by rw [hl]; omega)]
  simp


end
end ColdStartV13.VisitActualMixedGainTape
