import ColdStartV13.NamedGaussianCodec
import ColdStartV13.VisitComparisonReplay

/-! An injective finite source-labelled presentation of a recursive
comparison tape. Auxiliary read labels are never reused across siblings. -/
namespace ColdStartV13.VisitAddressedComparison

open ColdStartV13.VisitComparisonReplay ColdStartV13.VisitRecursiveGaussian
open ColdStartV13.VisitNormalizedProgram ColdStartV13.VisitDistinctReferences
open ColdStartV13.VisitController ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitStorageBridge ColdStartV13.VisitGrid ColdStartV13.NamedGaussianCodec
open MeasureTheory ProbabilityTheory

noncomputable section

abbrev Label (p : ℕ) := (List (Edge p) × NoiseRole) ⊕ GhostRole p

def labelPath {p : ℕ} : Label p → List (Edge p)
  | .inl (path,_) => path
  | .inr (.terminal path) => path
  | .inr (.inactive path _) => path

structure Codec {p d : ℕ} (C : CertifiedReturn (History p d) d) (base : List (Edge p))
    (read : ReplayTape p d → C.Tape) where
  I : Type
  [finite : Fintype I]
  name : I → Label p
  injective : Function.Injective name
  suffix : ∀ i, ∃ pre, labelPath (name i) = pre ++ base
  pack : (I → Space d) → C.Tape
  preserves : MeasurePreserving pack (product (stdGaussian (Space d))) C.law
  reads_exact : ∀ ω, pack (ω ∘ name) = read ω

attribute [instance] Codec.finite

theorem branch_paths_neq {p : ℕ} {a b : Edge p} (hab : a ≠ b) (l r t : List (Edge p)) :
    l ++ a::t ≠ r ++ b::t := by
  intro h
  change l ++ ([a] ++ t) = r ++ ([b] ++ t) at h
  simp only [← List.append_assoc] at h
  have e := congrArg List.getLast? (List.append_cancel_right h)
  simpa using hab (by simpa using e)

theorem branch_path_neq_base {p : ℕ} (a : Edge p) (l t : List (Edge p)) :
    l ++ a::t ≠ t := by
  intro h
  have e := congrArg List.length h
  simp only [List.length_append,List.length_cons] at e
  omega

def single {p d : ℕ} (tag : Label p) :
    Codec (terminal (History p d) d) (labelPath tag) (fun ω => ω tag) where
  I := Unit
  name := fun _ => tag
  injective := fun _ _ _ => Subsingleton.elim _ _
  suffix := fun _ => ⟨[],rfl⟩
  pack := fun ω => ω ()
  preserves := eval_preserves (stdGaussian (Space d))
  reads_exact := fun _ => rfl

theorem ref_path {p d : ℕ} {cfg : Config p d} (hG : Good cfg) (i : Fin cfg.row.refs.length) :
    (refTarget hG i).path = .reference (cfg.row.refs.get i).1 :: cfg.path := by
  have h := refTarget_is_refer hG i
  unfold referCfg at h
  cases hh : cfg.scope.getRow (cfg.row.refs.get i).1 with
  | none => rw [hh] at h; cases h
  | some row =>
    simp only [hh,Option.map_some,Option.some.injEq] at h
    rw [← h]

theorem ref_edge_injective {p d : ℕ} {cfg : Config p d} (hD : DistinctConfig cfg) :
    Function.Injective (fun i : Fin cfg.row.refs.length => Edge.reference (cfg.row.refs.get i).1) := by
  intro i j h
  have getSame : (cfg.row.refs.map Prod.fst).get
      ⟨i.val,by simpa only [List.length_map] using i.isLt⟩ =
      (cfg.row.refs.map Prod.fst).get ⟨j.val,by simpa only [List.length_map] using j.isLt⟩ := by
    simpa only [List.get_eq_getElem,List.getElem_map] using Edge.reference.inj h
  exact Fin.ext (congrArg (fun a : Fin (cfg.row.refs.map Prod.fst).length => a.val) (hD.1.injective_get getSame))


def conditionalRead {p d : ℕ} (b : Prop) [Decidable b]
    (r s : CertifiedReturn (History p d) d)
    (rRead : ReplayTape p d → r.Tape) (sRead : ReplayTape p d → s.Tape)
    (ω : ReplayTape p d) : (if b then r else s).Tape := by
  split
  · exact rRead ω
  · exact sRead ω

def conditionalCodec {p d : ℕ} (b : Prop) [D : Decidable b]
    {r s : CertifiedReturn (History p d) d} {base : List (Edge p)}
    {rRead : ReplayTape p d → r.Tape} {sRead : ReplayTape p d → s.Tape}
    (R : b → Codec r base rRead) (S : ¬b → Codec s base sRead) :
      Codec (if b then r else s) base (conditionalRead b r s rRead sRead) := by
  cases D with
  | isTrue h => exact R h
  | isFalse h => exact S h

def nodeName {p : ℕ} {I J : Type} {R : I → Type} {O : J → Type}
    (path : List (Edge p)) (ar : ∀ i,R i → Label p) (ao : ∀ j,O j → Label p)
    (x : (((Unit ⊕ (Σ i,R i)) ⊕ Unit) ⊕ (Σ j,O j))) : Label p :=
  match x with
  | .inl (.inl (.inl _)) => .inl (path,.shift)
  | .inl (.inl (.inr ⟨i,x⟩)) => ar i x
  | .inl (.inr _) => .inl (path,.auxiliary)
  | .inr ⟨j,x⟩ => ao j x

/-- The only possible overlaps in the nested tape would be parent vs child
or children with different first edges. Neither can share a full name. -/
theorem node_name_injective {p : ℕ} {I J : Type} {R : I → Type} {O : J → Type}
    (path : List (Edge p)) (ref : I → Edge p) (out : J → Edge p)
    (hr : Function.Injective ref) (ho : Function.Injective out) (hd : ∀ i j, ref i ≠ out j)
    (ar : ∀ i,R i → Label p) (ao : ∀ j,O j → Label p)
    (hir : ∀ i, Function.Injective (ar i)) (hio : ∀ j, Function.Injective (ao j))
    (hsr : ∀ i x, ∃ head, labelPath (ar i x)=head++ref i::path)
    (hso : ∀ j x, ∃ head, labelPath (ao j x)=head++out j::path) :
    Function.Injective (nodeName path ar ao) := by
  have notRef (i) (x) : labelPath (ar i x) ≠ path := by
    obtain ⟨l,hl⟩ := hsr i x
    rw [hl]
    exact branch_path_neq_base _ _ _
  have notOut (i) (x) : labelPath (ao i x) ≠ path := by
    obtain ⟨l,hl⟩ := hso i x
    rw [hl]
    exact branch_path_neq_base _ _ _
  have codedRef : Function.Injective (fun u : Σ i,R i => ar u.1 u.2) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    by_cases he : i=j
    · subst j
      exact congrArg (Sigma.mk i) (hir i h)
    · obtain ⟨l,hl⟩ := hsr i x
      obtain ⟨r,hR⟩ := hsr j y
      exact (branch_paths_neq (fun eq => he (hr eq)) l r path
        (hl.symm.trans ((congrArg labelPath h).trans hR))).elim
  have codedOut : Function.Injective (fun u : Σ j,O j => ao u.1 u.2) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    by_cases he : i=j
    · subst j
      exact congrArg (Sigma.mk i) (hio i h)
    · obtain ⟨l,hl⟩ := hso i x
      obtain ⟨r,hR⟩ := hso j y
      exact (branch_paths_neq (fun eq => he (ho eq)) l r path
        (hl.symm.trans ((congrArg labelPath h).trans hR))).elim
  have cross (i j x y) : ar i x ≠ ao j y := by
    intro h
    obtain ⟨l,hl⟩ := hsr i x
    obtain ⟨r,hR⟩ := hso j y
    exact branch_paths_neq (hd i j) l r path (hl.symm.trans ((congrArg labelPath h).trans hR))
  rintro (((x|⟨i,x⟩)|x)|⟨i,x⟩) (((y|⟨j,y⟩)|y)|⟨j,y⟩) h
  · rfl
  · exact (notRef j y (congrArg labelPath h).symm).elim
  · cases h
  · exact (notOut j y (congrArg labelPath h).symm).elim
  · exact (notRef i x (congrArg labelPath h)).elim
  · exact congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inr) (codedRef h)
  · exact (notRef i x (congrArg labelPath h)).elim
  · exact (cross i j x y h).elim
  · cases h
  · exact (notRef j y (congrArg labelPath h).symm).elim
  · rfl
  · exact (notOut j y (congrArg labelPath h).symm).elim
  · exact (notOut i x (congrArg labelPath h)).elim
  · exact (cross j i y x h.symm).elim
  · exact (notOut i x (congrArg labelPath h)).elim
  · exact congrArg Sum.inr (codedOut h)

variable {A K s d : ℕ}

def compileCodec (M : ComparisonModel A K s d) (hA : 90≤A) (hK : 16≤K)
    (hdy : K=2^s) (hcut : A^2≤K) :
    ∀ (k n : ℕ) (cfg : Config (s*A) d) (live : Live A K s d n cfg) (hDepth : n+k+1=K/2),
      Codec (compile M hA hK hdy hcut k n cfg live hDepth) cfg.path
        (compiledTapeRead M hA hK hdy hcut k n cfg live hDepth)
  | 0,_,cfg,_,_ => single (.inr (.terminal cfg.path))
  | k+1,n,cfg,live,hDepth => by
    have hd : n+1<K/2 := by omega
    have hc : n+1+k+1=K/2 := by omega
    have hG := (liveDistinct live).1
    let re := fun i : Fin cfg.row.refs.length => Edge.reference (cfg.row.refs.get i).1
    let oe := fun i : Clock (s*A) => Edge.output (p:=s*A) i.val
    let rc := fun i : Fin cfg.row.refs.length => refTarget hG i
    let oc := fun i : Clock (s*A) => outTarget (A:=A) (K:=K) cfg i
    have rl (i : Fin cfg.row.refs.length) : Live A K s d (n+1) (rc i) :=
      Live.reference live (cfg.row.refs.get i).1 (refTarget_is_refer hG i) hd
    have ol (i : Clock (s*A)) : Live A K s d (n+1) (oc i) :=
      Live.output live 0 0 i hd
    let refs := fun i : Fin cfg.row.refs.length =>
      if (cfg.row.refs.get i).2=0 then terminal (History (s*A) d) d else
        compile M hA hK hdy hcut k (n+1) (rc i) (rl i) hc
    let outs := fun i : Clock (s*A) =>
      compile M hA hK hdy hcut k (n+1) (oc i) (ol i) hc
    let readRefs (i : Fin cfg.row.refs.length) : ReplayTape (s*A) d → (refs i).Tape :=
      conditionalRead ((cfg.row.refs.get i).2=0) (terminal _ _)
        (compile M hA hK hdy hcut k (n+1) (rc i) (rl i) hc)
        (fun ω => ω (.inr (.inactive (re i :: cfg.path) i.val)))
        (compiledTapeRead M hA hK hdy hcut k (n+1) (rc i) (rl i) hc)
    let readOuts (i : Clock (s*A)) := compiledTapeRead M hA hK hdy hcut k (n+1) (oc i) (ol i) hc
    have R (i : Fin cfg.row.refs.length) : Codec (refs i) (re i :: cfg.path) (readRefs i) := by
      apply conditionalCodec ((cfg.row.refs.get i).2=0)
      · intro _
        exact single (.inr (.inactive (re i::cfg.path) i.val))
      · intro _
        have c := compileCodec M hA hK hdy hcut k (n+1) (rc i) (rl i) hc
        have he : (rc i).path = re i :: cfg.path := ref_path hG i
        exact he ▸ c
    have O (i : Clock (s*A)) : Codec (outs i) (oe i :: cfg.path) (readOuts i) :=
      compileCodec M hA hK hdy hcut k (n+1) (oc i) (ol i) hc
    let Ix := (((Unit ⊕ (Σ i,(R i).I)) ⊕ Unit) ⊕ (Σ j,(O j).I))
    let name : Ix → Label (s*A) := nodeName cfg.path (fun i => (R i).name) (fun i => (O i).name)
    let pack (ω : Ix → Space d) :=
      (((ω (.inl (.inl (.inl ()))),fun i => (R i).pack (fun x => ω (.inl (.inl (.inr ⟨i,x⟩))))),
        ω (.inl (.inr ()))),fun j => (O j).pack (fun x => ω (.inr ⟨j,x⟩)))
    refine
      { I := Ix
        name := name
        injective := ?_
        suffix := ?_
        pack := pack
        preserves := ?_
        reads_exact := ?_ }
    · exact node_name_injective cfg.path re oe (ref_edge_injective (liveDistinct live).2)
        (fun _ _ eq => Fin.ext (Edge.output.inj eq)) (fun _ _ eq => by cases eq)
        (fun i => (R i).name) (fun i => (O i).name)
        (fun i => (R i).injective) (fun i => (O i).injective)
        (fun i => (R i).suffix) (fun i => (O i).suffix)
    · rintro (((_|⟨i,x⟩)|_)|⟨i,x⟩)
      · exact ⟨[],rfl⟩
      · obtain ⟨l,hl⟩ := (R i).suffix x
        exact ⟨l ++ [re i],by simpa only [name,nodeName,List.append_assoc,List.singleton_append] using hl⟩
      · exact ⟨[],rfl⟩
      · obtain ⟨l,hl⟩ := (O i).suffix x
        exact ⟨l ++ [oe i],by simpa only [name,nodeName,List.append_assoc,List.singleton_append] using hl⟩
    · exact node_product (stdGaussian (Space d)) (fun i => (refs i).law) (fun i => (outs i).law)
        (fun i => (R i).pack) (fun i => (O i).pack)
        (fun i => (R i).preserves) (fun i => (O i).preserves)
    · intro ω
      change pack (ω ∘ name) =
        (((ω (.inl (cfg.path,.shift)),fun i => readRefs i ω),ω (.inl (cfg.path,.auxiliary))),
          fun i => readOuts i ω)
      have eR : (fun i => (R i).pack (ω ∘ (R i).name)) = (fun i => readRefs i ω) :=
        funext (fun i => (R i).reads_exact ω)
      have eO : (fun i => (O i).pack (ω ∘ (O i).name)) = (fun i => readOuts i ω) :=
        funext (fun i => (O i).reads_exact ω)
      exact congrArg₂ (fun r o =>
        (((ω (.inl (cfg.path,.shift)),r),ω (.inl (cfg.path,.auxiliary))),o)) eR eO

/-- The actual named (augmented) replay maps independent standard draws to
the exact module-compiled law, for every valid depth and live geometry. -/
theorem addressed_tape_law (M : ComparisonModel A K s d) (hA : 90≤A) (hK : 16≤K)
    (hdy : K=2^s) (hcut : A^2≤K) (k n : ℕ) (cfg : Config (s*A) d)
    (live : Live A K s d n cfg) (hDepth : n+k+1=K/2) :
    MeasurePreserving (compiledTapeRead M hA hK hdy hcut k n cfg live hDepth)
      (Measure.infinitePi (fun _ : Label (s*A) => stdGaussian (Space d)))
      (compile M hA hK hdy hcut k n cfg live hDepth).law := by
  let c := compileCodec M hA hK hdy hcut k n cfg live hDepth
  have hread : (fun ω => c.pack (ω ∘ c.name)) =
      compiledTapeRead M hA hK hdy hcut k n cfg live hDepth := funext c.reads_exact
  rw [← hread]
  exact c.preserves.comp (labelled_iid (stdGaussian (Space d)) c.name c.injective)

theorem addressed_replay_standard (M : ComparisonModel A K s d) (hA : 90≤A) (hK : 16≤K)
    (hdy : K=2^s) (hcut : A^2≤K) (k n : ℕ) (cfg : Config (s*A) d)
    (live : Live A K s d n cfg) (hDepth : n+k+1=K/2) (h : History (s*A) d) :
    (Measure.infinitePi (fun _ : Label (s*A) => stdGaussian (Space d))).map
      (replayNormalized M hA hK hdy hcut k n cfg live hDepth h) = stdGaussian (Space d) := by
  let C := compile M hA hK hdy hcut k n cfg live hDepth
  have hm : Measurable (C.run ∘ Prod.mk h) := C.runMeasurable.comp measurable_prodMk_left
  have mp := addressed_tape_law M hA hK hdy hcut k n cfg live hDepth
  change (Measure.infinitePi _).map
    ((C.run ∘ Prod.mk h) ∘ compiledTapeRead M hA hK hdy hcut k n cfg live hDepth) = _
  rw [← Measure.map_map hm mp.measurable,mp.map_eq]
  exact C.normalized h

end
end ColdStartV13.VisitAddressedComparison
