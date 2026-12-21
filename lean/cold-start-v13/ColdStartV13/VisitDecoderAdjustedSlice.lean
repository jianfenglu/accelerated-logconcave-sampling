import ColdStartV13.VisitSourceAuxiliaryJoint
import ColdStartV13.VisitRecursiveGaussianActual
import ColdStartV13.VisitDecoderRayTape

/-! A fixed-entry decoder visit uses the comparison-adjusted shift on its
actual elementary tape. The reference subcalls are the recursively proved
posterior comparison program, not fresh surrogate return variables. -/
namespace ColdStartV13.VisitDecoderAdjustedSlice

open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitController ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitDistinctReferences ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRecursiveGaussian
open ColdStartV13.VisitRecursiveGaussianActual ColdStartV13.VisitComparisonReplay
open ColdStartV13.VisitConditionalReplay ColdStartV13.VisitReplaySupport
open ColdStartV13.VisitSourceAuxiliaryJoint ColdStartV13.VisitProductionComparison
open ColdStartV13.VisitAddressedComparison ColdStartV13.VisitSubtreeTape
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianFreshness
open ColdStartV13.VisitShiftVariance ColdStartV13.VisitGaussianBlocks
open ColdStartV13.VisitZeroVarianceSlots ColdStartV13.VisitDecoderRayTape
open scoped ProbabilityTheory

noncomputable section
variable {A K s d n k p : ℕ}

private theorem internal_suffix (q L : ℝ) (k : ℕ)
    {cfg c : Config p d} (hG : Good cfg) (hD : DistinctConfig cfg)
    (h : c ∈ internalConfigs q L 0 (fun _ _ => 0) k cfg) :
    ∃ lead, c.path=lead++cfg.path := by
  induction k generalizing cfg with
  | zero => simp [internalConfigs] at h
  | succ k ih =>
    rw [internalConfigs,List.mem_cons] at h
    rcases h with rfl|h
    · exact ⟨[],rfl⟩
    · obtain ⟨⟨edge,o⟩,ho,hm⟩ := List.mem_flatMap.mp h
      cases o with
      | none => simp at hm
      | some x =>
        obtain ⟨hG',hD',hpath⟩ := children_properties q L 0 (fun _ _ => 0) k cfg hG hD edge x ho
        obtain ⟨lead,he⟩ := ih hG' hD' (show c ∈ internalConfigs q L 0 (fun _ _ => 0) k x from hm)
        exact ⟨lead++[edge],by rw [he,hpath,List.append_assoc]; rfl⟩

theorem subtree_suffix (q L : ℝ) (k : ℕ) {cfg : Config p d} (hG : Good cfg)
    (hD : DistinctConfig cfg) {t : Request p} (h : t ∈ subtreeTape q L k cfg) :
    ∃ lead, t.1=lead++cfg.path := by
  obtain ⟨c,hc,ht⟩ := List.mem_flatMap.mp h
  obtain ⟨role,_,rfl⟩ := List.mem_map.mp ht
  exact internal_suffix q L k hG hD hc

def decoderTagOf (a : Request p) : VectorTag p :=
  .decoderVisit a.1 a.2

theorem decoderTagOf_injective (p : ℕ) : Function.Injective (decoderTagOf (p:=p)) :=
  decoder_tag_injective p

def rayPastAddress (p d j : ℕ) (path : List (Edge p)) : (Fin 2×Fin d)→Address d :=
  fun i => .inr (⟨p,if i.1=0 then .decoderVisit path .shift else .decoderBase j⟩,i.2)

def readRayPair (d : ℕ) (z : Fin 2×Fin d→ℝ) : Space d×Space d :=
  (toLp 2 (fun i => z (0,i)),toLp 2 (fun i => z (1,i)))

theorem readRayPair_measurable (d : ℕ) : Measurable (readRayPair d) := by
  have hto : Measurable (toLp 2 : Vec d→Space d) := WithLp.measurable_toLp 2 (Vec d)
  exact (hto.comp (Measurable.of_eval (fun i => measurable_pi_apply (0,i)))).prodMk
    (hto.comp (Measurable.of_eval (fun i => measurable_pi_apply (1,i))))

def rayPair (p j : ℕ) (path : List (Edge p)) (ω : Realization d) : Space d×Space d :=
  readRayPair d (fun i => ω (rayPastAddress p d j path i))

theorem rayPair_measurable (p j : ℕ) (path : List (Edge p)) : Measurable (rayPair (d:=d) p j path) :=
  (readRayPair_measurable d).comp (Measurable.of_eval (fun i =>
    measurable_pi_apply (rayPastAddress p d j path i)))

theorem rayPair_law (p j : ℕ) (path : List (Edge p)) :
    (baseMeasure d).map (rayPair p j path) =
      (stdGaussian (Space d)).prod (stdGaussian (Space d)) := by
  let N := VectorTag.decoderVisit path .shift
  let G := VectorTag.decoderBase (p:=p) j
  let A₁ : Fin d→Address d := fun i => .inr (⟨p,N⟩,i)
  let A₂ : Fin d→Address d := fun i => .inr (⟨p,G⟩,i)
  have hD (i₁ i₂ : Fin d) : A₁ i₁ ≠ A₂ i₂ := by
    intro h
    have ht : N=G :=
      eq_of_heq ((Sigma.mk.inj_iff (β:=fun p => VectorTag p)).mp (congrArg Prod.fst (Sum.inr.inj h))).2
    change VectorTag.decoderVisit path .shift=VectorTag.decoderBase (p:=p) j at ht
    cases ht
  have hto : Measurable (toLp 2 : Vec d→Space d) := WithLp.measurable_toLp 2 (Vec d)
  have hI := addressGroups_after_maps A₁ A₂ hD (toLp 2) (toLp 2) hto hto
  have h1 := vector_standard_withLp (d:=d) N
  have h2 := vector_standard_withLp (d:=d) G
  change (baseMeasure d).map (fun ω =>
    (toLp 2 (readVector ω N),toLp 2 (readVector ω G)))=_
  rw [hI.map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable,h1.map_eq,h2.map_eq]

variable {cfg : Config (s*A) d}

def sliceTarget (live : Live A K s d n cfg) (i : Fin cfg.row.refs.length) : Config (s*A) d :=
  refTarget (liveDistinct live).1 i

theorem sliceTarget_live (live : Live A K s d n cfg) (hd : n+1<K/2) (i : Fin cfg.row.refs.length) :
    Live A K s d (n+1) (sliceTarget live i) :=
  Live.reference live (cfg.row.refs.get i).1 (refTarget_is_refer (liveDistinct live).1 i) hd

def sliceRead (live : Live A K s d n cfg) (i : Fin cfg.row.refs.length) :
    Fin (auxiliaryTape A K s k (sliceTarget live i)).length × Fin d → Address d :=
  rawAddress _ decoderTagOf

theorem sliceRead_path (live : Live A K s d n cfg) (hd : n+1<K/2) (i : Fin cfg.row.refs.length)
    (v : Fin (auxiliaryTape A K s k (sliceTarget live i)).length × Fin d) :
    ∃ l, ((auxiliaryTape A K s k (sliceTarget live i)).get v.1).1 =
      l ++ .reference (cfg.row.refs.get i).1 :: cfg.path := by
  have hv := sliceTarget_live live hd i
  obtain ⟨l,hl⟩ := subtree_suffix _ _ _ (liveDistinct hv).1 (liveDistinct hv).2
    (List.get_mem (auxiliaryTape A K s k (sliceTarget live i)) v.1)
  exact ⟨l,hl.trans (congrArg (l++·) (ref_path (liveDistinct live).1 i))⟩

theorem sliceRead_injective (live : Live A K s d n cfg) (hd : n+1<K/2) :
    Function.Injective (Sigma.uncurry (sliceRead (k:=k) live)) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have he := Sum.inr.inj h
  have he' : decoderTagOf ((auxiliaryTape A K s k (sliceTarget live i)).get u.1) =
      decoderTagOf ((auxiliaryTape A K s k (sliceTarget live j)).get v.1) :=
    eq_of_heq ((Sigma.mk.inj_iff (β:=fun p => VectorTag p)).mp (congrArg Prod.fst he)).2
  have hb := congrArg Prod.fst ((decoderTagOf_injective (s*A)) he')
  obtain ⟨l,hl⟩ := sliceRead_path live hd i u
  obtain ⟨r,hr⟩ := sliceRead_path live hd j v
  rw [hl,hr] at hb
  have hi : i=j := (ref_edge_injective (liveDistinct live).2) (by
    by_contra! hne
    exact branch_paths_neq hne l r cfg.path hb)
  subst j
  exact congrArg (fun v => Sigma.mk i v)
    (rawAddress_injective (auxTape_nodup k (sliceTarget_live live hd i)) (decoderTagOf_injective _) h)

theorem sliceRead_disjoint_ray (live : Live A K s d n cfg) (hd : n+1<K/2) (j : ℕ)
    (a : Fin 2×Fin d) (i : Fin cfg.row.refs.length)
    (v : Fin (auxiliaryTape A K s k (sliceTarget live i)).length × Fin d) :
    rayPastAddress (s*A) d j cfg.path a ≠ sliceRead (k:=k) live i v := by
  intro h
  have hh := Sum.inr.inj h
  have ht : (if a.1=0 then VectorTag.decoderVisit cfg.path .shift else .decoderBase j) =
      decoderTagOf ((auxiliaryTape A K s k (sliceTarget live i)).get v.1) :=
    eq_of_heq ((Sigma.mk.inj_iff (β:=fun p => VectorTag p)).mp (congrArg Prod.fst hh)).2
  by_cases ha : a.1=0
  · rw [ite_eq_left ha,decoderTagOf] at ht
    have hp := (VectorTag.decoderVisit.inj ht).1.symm
    obtain ⟨l,hl⟩ := sliceRead_path live hd i v
    exact branch_path_neq_base _ l cfg.path (hl.symm.trans hp)
  · rw [ite_eq_right ha,decoderTagOf] at ht
    cases ht

def sliceReturns (U : SourcePrior d) (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (depth : n+(k+2)+1=K/2) (h : History (s*A) d) (ω : Realization d)
    (i : Fin cfg.row.refs.length) : Space d :=
  replayNormalized (actualModel hA hK hdy hcut U) hA hK hdy hcut (k+1) (n+1)
    (sliceTarget live i) (sliceTarget_live live (by omega) i) (by omega)
    (referenceHistory (cfg.row.refs.get i).1 h) (productionRead decoderTagOf ω)

theorem slice_returns_joint (U : SourcePrior d) (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (depth : n+(k+2)+1=K/2) (h : History (s*A) d) (j : ℕ) :
    let γ := stdGaussian (Space d)
    (baseMeasure d).map (fun ω => (rayPair (s*A) j cfg.path ω,sliceReturns U live hA hK hdy hcut depth h ω)) =
      (γ.prod γ).prod (Measure.pi fun _ : Fin cfg.row.refs.length => γ) := by
  intro γ
  let M := actualModel hA hK hdy hcut U
  have hd : n+1<K/2 := by omega
  have hDepth : n+1+(k+1)+1=K/2 := by omega
  have hj := source_auxiliary_array_joint M hA hK hdy hcut k (n+1)
    (sliceTarget live) (sliceTarget_live live hd) hDepth (fun i => ref_task (liveDistinct live).1 i)
    (rayPastAddress (s*A) d j cfg.path) (readRayPair d) (readRayPair_measurable d)
    (fun i (_ : Space d×Space d) => referenceHistory (cfg.row.refs.get i).1 h)
    (fun _ => measurable_const) decoderTagOf (decoderTagOf_injective _)
    (sliceRead_injective live hd) (sliceRead_disjoint_ray live hd j)
  change (baseMeasure d).map _ = ((baseMeasure d).map (rayPair (s*A) j cfg.path)).prod _ at hj
  rw [rayPair_law] at hj
  exact hj

def adjustedPair (U : SourcePrior d) (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (depth : n+(k+2)+1=K/2) (h : History (s*A) d) (j : ℕ) (ω : Realization d) : Space d×Space d :=
  let pair := rayPair (s*A) j cfg.path ω
  (referenceProjection (Precision.q A K) (k+1) cfg
    (packingWithFirst (pair.1,sliceReturns U live hA hK hdy hcut depth h ω)),pair.2)

theorem adjustedPair_law (U : SourcePrior d) (live : Live A K s d n cfg)
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (depth : n+(k+2)+1=K/2) (h : History (s*A) d) (j : ℕ) :
    (baseMeasure d).map (adjustedPair U live hA hK hdy hcut depth h j) =
      (stdGaussian (Space d)).prod (stdGaussian (Space d)) := by
  let γ := stdGaussian (Space d)
  let ν := Measure.pi fun _ : Fin cfg.row.refs.length => γ
  let W := referenceProjection (Precision.q A K) (k+1) cfg ∘ packingWithFirst
  let R := fun z : (Space d×Space d)×(Fin cfg.row.refs.length→Space d) => ((z.1.1,z.2),z.1.2)
  have h1 := measurePreserving_prodAssoc γ γ ν
  have h2 := (MeasurePreserving.id γ).prod (Measure.measurePreserving_swap (μ:=γ) (ν:=ν))
  have h3 := (measurePreserving_prodAssoc γ ν γ).symm MeasurableEquiv.prodAssoc
  have hR : MeasurePreserving R ((γ.prod γ).prod ν) ((γ.prod ν).prod γ) := h3.comp (h2.comp h1)
  have hW : Measurable W := by
    unfold W packingWithFirst
    exact (ContinuousLinearMap.continuous _).measurable.comp
      ((measurable_blockPacking _ _).comp (MeasurableEquiv.piFinSuccAbove _ _).symm.measurable)
  have hL := slice_returns_joint U live hA hK hdy hcut depth h j
  let T := fun ω => (rayPair (s*A) j cfg.path ω,sliceReturns U live hA hK hdy hcut depth h ω)
  have hT : Measurable T := by
    apply (rayPair_measurable _ _ _).prodMk
    apply Measurable.of_eval
    intro i
    let f := rawReplay (actualModel hA hK hdy hcut U) hA hK hdy hcut
      k (n+1) (sliceTarget_live live (by omega) i) (by omega)
    have hf : Measurable (Function.uncurry f) :=
      rawReplay_measurable _ hA hK hdy hcut k (n+1) (sliceTarget_live live (by omega) i) (by omega)
    let R' (ω : Realization d) := fun v => ω (sliceRead (k:=k) live i v)
    have h' : Measurable R' := Measurable.of_eval (fun v => measurable_pi_apply _)
    have he : (fun ω => (T ω).2 i) =
        (Function.uncurry f) ∘ (fun ω => (referenceHistory (cfg.row.refs.get i).1 h,R' ω)) := by
      funext ω
      exact (source_raw_read_eq (actualModel hA hK hdy hcut U) hA hK hdy hcut
        k (n+1) (sliceTarget_live live (by omega) i) (by omega)
        (ref_task (liveDistinct live).1 i) decoderTagOf (referenceHistory (cfg.row.refs.get i).1 h) ω).symm
    rw [he]
    exact hf.comp (measurable_const.prodMk h')
  change (baseMeasure d).map ((Prod.map W id ∘ R) ∘ T)=_
  rw [← Measure.map_map ((hW.prodMap measurable_id).comp hR.measurable) hT,hL,
    ← Measure.map_map (hW.prodMap measurable_id) hR.measurable,hR.map_eq,
    ← Measure.map_prod_map _ _ hW measurable_id,Measure.map_id]
  have hℓ : K/2-(n+2)=k+1 := by omega
  have hw := live_shift_from_independent_blocks live hA hK hdy hcut (by omega)
  rw [hℓ] at hw
  exact congrArg (fun μ : Measure (Space d) => μ.prod γ) hw

end
end ColdStartV13.VisitDecoderAdjustedSlice

#print axioms ColdStartV13.VisitDecoderAdjustedSlice.slice_returns_joint
#print axioms ColdStartV13.VisitDecoderAdjustedSlice.adjustedPair_law
