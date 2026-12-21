import ColdStartV13.VisitCanonicalTreeEnvelope
import ColdStartV13.VisitDecoderRayReplay
import ColdStartV13.VisitDecoderFirstReferences
import ColdStartV13.VisitSubtreeTape

/-! The finite coupled dependency family of the literal decoder. The
main ray takes only output zero; every nonzero reference enters a full
auxiliary subtree. The depth is shared by both kinds of edge, and each
raw and signed child uses the original retained tape. -/
namespace ColdStartV13.VisitDependencyFamily

open MeasureTheory WithLp
open ColdStartV13.VisitCanonicalAuxiliary ColdStartV13.VisitCanonicalTreeEnvelope
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitDistinctReferences ColdStartV13.VisitDeterministicDraws
open ColdStartV13.VisitRecursiveGaussian ColdStartV13.VisitRecursiveGaussianActual
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoupledDiscrepancy
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitProjectionCache
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitDecoderTerminalShift
open ColdStartV13.VisitDecoderRayReplay ColdStartV13.VisitDecoderRayTape
open ColdStartV13.VisitProductionComparison ColdStartV13.VisitDecoderTapeLaw
open ColdStartV13.VisitReplaySupport ColdStartV13.VisitDecoderAdjustedSlice
open ColdStartV13.VisitDecoderArithmeticCore

noncomputable section
variable {A K s d k m : ℕ} {Ω : Type*}

structure Point (cfg : Config (s*A) d) where
  raw : Config (s*A) d
  shape : eraseCfg raw=eraseCfg cfg
  signed : History (s*A) d
  tape : Realization d
  cache : Cache (s*A) d

variable {cfg : Config (s*A) d}

def Point.noise (z : Point cfg) : Noise (s*A) d := decoderAuxNoise z.cache z.tape

theorem Point.task (z : Point cfg) : z.raw.task=cfg.task :=
  show (eraseCfg z.raw).task=(eraseCfg cfg).task from
    congrArg (fun c : Config (s*A) d=>c.task) z.shape

def Point.asAux (z : Point cfg) (h : cfg.task=.auxiliary) : State cfg :=
  ⟨z.raw,z.shape,z.task.trans h,z.signed,z.tape,z.cache⟩

def Point.ofAux (z : State cfg) : Point cfg := ⟨z.raw,z.sameShape,z.comparison,z.tape,z.cache⟩

@[simp] theorem Point.asAux_ofAux (z : State cfg) (h : cfg.task=.auxiliary) :
    (Point.ofAux z).asAux h=z := by cases z; rfl

structure Node (P : Parameters A K s d) (k : ℕ) (Ω : Type*) where
  n : ℕ
  cfg : Config (s*A) d
  live : Live A K s d n cfg
  depth : n+k+1=K/2
  notPhysical : cfg.task≠.physical
  points : Ω→Point cfg

variable {P : Parameters A K s d}

theorem Node.case_aux_or_decode (v : Node P k Ω) :
    v.cfg.task=.auxiliary ∨ v.cfg.task=.decode := by
  cases h : v.cfg.task with
  | physical => exact (v.notPhysical h).elim
  | auxiliary => exact Or.inl rfl
  | decode => exact Or.inr rfl

def Node.auxStates (v : Node P k Ω) (h : v.cfg.task=.auxiliary) : Ω→State v.cfg :=
  fun ω => (v.points ω).asAux h

def Node.ref (v : Node P (k+1) Ω) (i : Fin v.cfg.row.refs.length) : Node P k Ω := by
  let c := refTarget (liveDistinct v.live).1 i
  have hl : Live A K s d (v.n+1) c :=
    Live.reference v.live (v.cfg.row.refs.get i).1
      (refTarget_is_refer (liveDistinct v.live).1 i) (by have := v.depth; omega)
  refine ⟨v.n+1,c,hl,by have := v.depth; omega,?_,fun ω=>?_⟩
  · have h : c.task=.auxiliary := VisitReplaySupport.ref_task (liveDistinct v.live).1 i
    simp [h]
  · let z := v.points ω
    let H := actual_reference_target z.raw z.shape v.live i
    exact ⟨H.choose,H.choose_spec.2,
      referenceHistory (v.cfg.row.refs.get i).1 z.signed,z.tape,z.cache⟩

theorem Node.ref_task (v : Node P (k+1) Ω) (i : Fin v.cfg.row.refs.length) :
    (v.ref i).cfg.task=.auxiliary := VisitReplaySupport.ref_task (liveDistinct v.live).1 i

theorem Node.ref_raw (v : Node P (k+1) Ω) (i : Fin v.cfg.row.refs.length) (ω : Ω) :
    referCfg (v.points ω).raw (v.cfg.row.refs.get i).1=some ((v.ref i).points ω).raw :=
  (actual_reference_target (v.points ω).raw (v.points ω).shape v.live i).choose_spec.1

theorem Node.ref_auxStates (v : Node P (k+1) Ω) (i : Fin v.cfg.row.refs.length)
    (h : v.cfg.task=.auxiliary) :
    (v.ref i).auxStates (v.ref_task i) = fun ω => (v.auxStates h ω).reference v.live i := rfl

theorem Node.ref_tape (v : Node P (k+1) Ω) (i : Fin v.cfg.row.refs.length) (ω : Ω) :
    ((v.ref i).points ω).tape=(v.points ω).tape ∧
    ((v.ref i).points ω).cache=(v.points ω).cache := ⟨rfl,rfl⟩

def Node.out (v : Node P (k+1) Ω) (grad : Vec d→Vec d) (i : Clock (s*A)) :
    Node P k Ω := by
  let c := outTarget (A:=A) (K:=K) v.cfg i
  have hl : Live A K s d (v.n+1) c := Live.output v.live 0 0 i (by have := v.depth; omega)
  refine ⟨v.n+1,c,hl,by have := v.depth; omega,v.notPhysical,fun ω => ?_⟩
  let z := v.points ω
  let q := Precision.q A K
  let L := Precision.bits A K s
  let raw := outputCfg z.raw (actualGrid q L grad z.noise k z.raw) i
  have hRaw : eraseCfg raw =
      eraseCfg (outputCfg (eraseCfg z.raw) (gridRows q L (eraseCfg z.raw) 0 0) i) := by
    unfold raw actualGrid
    exact output_erase q L z.raw _ _ 0 0 i
  have hCmp := output_erase q L v.cfg 0 0 0 0 i
  rw [z.shape] at hRaw
  let pair := if v.cfg.task=.auxiliary then localPair P k v.live v.depth z.signed
      (productionRead decoderTagOf z.tape) else
    sourceDecoderPair P.prior v.live P.large P.grid P.dyadic P.cutoff k v.depth z.signed v.n z.tape
  exact ⟨raw,hRaw.trans hCmp.symm,
    outputHistory v.cfg.scope.length i (P.model.comparison v.live) (z.signed,pair),z.tape,z.cache⟩

theorem Node.out_task (v : Node P (k+1) Ω) (grad : Vec d→Vec d) (i : Clock (s*A)) :
    (v.out grad i).cfg.task=v.cfg.task := rfl

theorem Node.out_auxStates (v : Node P (k+1) Ω) (grad : Vec d→Vec d) (i : Clock (s*A))
    (h : v.cfg.task=.auxiliary) :
    (v.out grad i).auxStates ((v.out_task grad i).trans h) =
      fun ω => (v.auxStates h ω).output P v.live v.depth grad i := by
  funext ω
  simp only [Node.auxStates,Node.out,h,ite_true]
  rfl

theorem Node.out_signed_decoder (v : Node P (k+1) Ω) (grad : Vec d→Vec d) (ω : Ω)
    (hd : v.cfg.task=.decode) :
    ((v.out grad 0).points ω).signed =
      outputHistory v.cfg.scope.length 0 (P.model.comparison v.live)
        ((v.points ω).signed,sourceDecoderPair P.prior v.live P.large P.grid P.dyadic P.cutoff
          k v.depth (v.points ω).signed v.n (v.points ω).tape) := by
  simp [Node.out,hd,reduceCtorEq]

theorem Node.out_tape (v : Node P (k+1) Ω) (grad : Vec d→Vec d) (i : Clock (s*A)) (ω : Ω) :
    ((v.out grad i).points ω).tape=(v.points ω).tape ∧
    ((v.out grad i).points ω).cache=(v.points ω).cache := ⟨rfl,rfl⟩

def Node.refs (v : Node P (k+1) Ω) : List (Node P k Ω) :=
  ((List.finRange v.cfg.row.refs.length).filter fun i => (v.cfg.row.refs.get i).2≠0).map v.ref

def Node.outs (v : Node P (k+1) Ω) (grad : Vec d→Vec d) : List (Node P k Ω) :=
  (outputClocks (s*A) v.cfg.task).map (v.out grad)

def Node.children (v : Node P (k+1) Ω) (grad : Vec d→Vec d) : List (Node P k Ω) :=
  v.refs ++ v.outs grad

theorem Node.ref_mem (v : Node P (k+1) Ω) (grad : Vec d→Vec d)
    (i : Fin v.cfg.row.refs.length) (hi : (v.cfg.row.refs.get i).2≠0) :
    v.ref i∈v.children grad := by
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hi⟩,rfl⟩

theorem Node.out_mem (v : Node P (k+1) Ω) (grad : Vec d→Vec d) (i : Clock (s*A))
    (hi : v.cfg.task=.decode → i=0) :
    v.out grad i∈v.children grad := by
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨i,?_,rfl⟩
  by_cases h : v.cfg.task=.decode
  · simp [outputClocks,h,hi h]
  · simp [outputClocks,h]

theorem Node.children_progress (v : Node P (k+1) Ω) (grad : Vec d→Vec d)
    {w : Node P k Ω} (hw : w∈v.children grad) :
    w.n=v.n+1 ∧
    ∃ e : Edge (s*A), w.cfg.path=e::v.cfg.path := by
  rcases List.mem_append.mp hw with href|hout
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp href
    refine ⟨rfl,.reference (v.cfg.row.refs.get i).1,?_⟩
    have h := refTarget_is_refer (liveDistinct v.live).1 i
    unfold referCfg at h
    cases hh : v.cfg.scope.getRow (v.cfg.row.refs.get i).1 with
    | none => rw [hh] at h; cases h
    | some row =>
      rw [hh] at h
      exact (congrArg (fun c : Config (s*A) d=>c.path) (Option.some.inj h)).symm
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hout
    exact ⟨rfl,.output i.val,rfl⟩

/-- All terminal dependencies, including the terminal decoder position
and all off-ray auxiliary gradient leaves, on the common tape. -/
def terminalNodes (grad : Vec d→Vec d) : (k : ℕ)→Node P k Ω→List (Node P 0 Ω)
  | 0,v => [v]
  | k+1,v => (v.children grad).flatMap (terminalNodes grad k)

theorem terminal_nodes_nonempty (grad : Vec d→Vec d) (k : ℕ) (v : Node P k Ω) :
    ∃ w, w∈terminalNodes grad k v := by
  induction k with
  | zero => exact ⟨v,List.mem_singleton.mpr rfl⟩
  | succ k ih =>
    obtain ⟨w,hw⟩ := ih (v.out grad 0)
    exact ⟨w,List.mem_flatMap.mpr ⟨v.out grad 0,v.out_mem grad 0 (fun _=>rfl),hw⟩⟩

/-- The finite clock-word family used in the existing tree envelope
maps exactly into the auxiliary subset of this full source traversal. -/
theorem all_clock_words_covered [MeasurableSpace Ω] (grad : Vec d→Vec d) :
    ∀ (k : ℕ) (v : Node P k Ω) (h : v.cfg.task=.auxiliary) (w : Fin k→Clock (s*A)),
    ∃ t∈terminalNodes grad k v, ∃ ht : t.cfg.task=.auxiliary,
      (leafError P grad k v.n v.cfg v.live v.depth (v.auxStates h) w =
        nodeError P 0 t.live t.depth grad (t.auxStates ht)) ∧
      weight (Precision.q A K) 0 t.cfg=weight (Precision.q A K) k v.cfg
  | 0,v,h,_ => ⟨v,by simp [terminalNodes],h,rfl,rfl⟩
  | k+1,v,h,w => by
    let child := v.out grad (w 0)
    have hc : child.cfg.task=.auxiliary := h
    obtain ⟨t,ht,ha,he,hb⟩ := all_clock_words_covered grad k child hc (Fin.tail w)
    refine ⟨t,List.mem_flatMap.mpr ⟨child,v.out_mem grad (w 0)
      (by intro hd; rw [h] at hd; cases hd),ht⟩,ha,?_,
      hb.trans (output_weight_eq P v.live (k:=k) (w 0))⟩
    rw [← he]
    rw [leafError]
    change leafError P grad k child.n child.cfg child.live child.depth _ (Fin.tail w)=_
    rw [Node.out_auxStates]

theorem actual_grid_eq (q L : ℝ) (grad : Vec d→Vec d) (w : Noise (s*A) d)
    (h : ℕ) (c : Config (s*A) d) :
    actualGrid q L grad w h c=generatedTable q L grad w h c := by
  unfold actualGrid generatedTable
  rw [← controller_shift_exact]
  rfl

theorem Node.out_raw (v : Node P (k+1) Ω) (grad : Vec d→Vec d) (i : Clock (s*A)) (ω : Ω) :
    ((v.out grad i).points ω).raw=
      outputCfg (v.points ω).raw
        (generatedTable (Precision.q A K) (Precision.bits A K s) grad
          (v.points ω).noise k (v.points ω).raw) i := by
  exact congrArg (fun table => outputCfg (v.points ω).raw table i) (actual_grid_eq _ _ _ _ _ _)

/-- No artificial recursive edge is introduced: children in the finite
coupled family are exactly the configurations visited by the raw controller.
Its zero-coefficient slots are not traversed, even at the decoder root. -/
theorem Node.raw_children_exact (v : Node P (k+1) Ω) (grad : Vec d→Vec d)
    (ω : Ω) (c : Config (s*A) d) :
    (∃ w∈v.children grad, (w.points ω).raw=c) ↔
      ∃ e : Edge (s*A), (e,some c)∈childEntries (Precision.q A K)
        (Precision.bits A K s) grad (v.points ω).noise k (v.points ω).raw := by
  have hRefs : (v.points ω).raw.row.refs=v.cfg.row.refs :=
    show (eraseCfg (v.points ω).raw).row.refs=(eraseCfg v.cfg).row.refs from
      congrArg (fun c : Config (s*A) d => c.row.refs) (v.points ω).shape
  have hActive : activeRefs (v.points ω).raw.row=activeRefs v.cfg.row := by
    unfold activeRefs
    rw [hRefs]
  have hTask := (v.points ω).task
  constructor
  · rintro ⟨w,hw,rfl⟩
    rcases List.mem_append.mp hw with hw|hw
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      have hz := of_decide_eq_true ((List.mem_filter.mp hi).2)
      refine ⟨.reference (v.cfg.row.refs.get i).1,List.mem_append_left _ ?_⟩
      apply List.mem_map.mpr
      refine ⟨v.cfg.row.refs.get i,?_,Prod.ext rfl (v.ref_raw i ω)⟩
      rw [hActive]
      exact List.mem_filter.mpr ⟨List.get_mem _ _,decide_eq_true hz⟩
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      refine ⟨.output i.val,List.mem_append_right _ ?_⟩
      apply List.mem_map.mpr
      exact ⟨i,by rwa [hTask],Prod.ext rfl (congrArg some (v.out_raw grad i ω).symm)⟩
  · rintro ⟨e,he⟩
    rcases List.mem_append.mp he with he|he
    · obtain ⟨aw,haw,hE⟩ := List.mem_map.mp he
      rw [hActive] at haw
      have hh := List.mem_filter.mp haw
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hh.1
      have hi' : (v.cfg.row.refs.get i).2≠0 := by rw [hi]; exact of_decide_eq_true hh.2
      have hC := congrArg Prod.snd hE
      change referCfg (v.points ω).raw aw.1=some c at hC
      rw [← hi,v.ref_raw i ω] at hC
      exact ⟨v.ref i,v.ref_mem grad i hi',Option.some.inj hC⟩
    · obtain ⟨i,hi,hE⟩ := List.mem_map.mp he
      rw [hTask] at hi
      have hp : v.cfg.task=.decode → i=0 := by
        intro hd
        simpa [outputClocks,hd] using hi
      exact ⟨v.out grad i,v.out_mem grad i hp,
        (v.out_raw grad i ω).trans (Option.some.inj (congrArg Prod.snd hE))⟩

/-- Root of the actual source decoder, with the exact signed fixed point
and the original decoder cache, rather than a newly coupled realization. -/
def sourceRoot (S : Setup A K s d m) (x : Space d) :
    Node (⟨S.prior,S.large,S.grid,S.dyadic,S.cutoff⟩ : Parameters A K s d) m (Realization d) := by
  let c := geometry A K s d 0
  refine ⟨0,c,geometry_live S (Nat.zero_le m),by simpa only [Nat.zero_add] using S.depth,
    by change Task.decode≠Task.physical; decide,fun ω=>?_⟩
  let t := readDecoderTape (p:=s*A) (k:=m) ω
  exact ⟨initialCfg .decode x.ofLp (t .root).ofLp (firstRoot (s*A)),
    erase_initial _ _ _ _ _ _,rootHistory S x (t .root),ω,
    (initialDecoderPaths (s*A) m).zip ((rayRows (s*A) m d).map fun f=>f t)⟩

/-- The decoder output follows a single zero-clock child. This node is
in the family, even though that terminal does not issue a gradient call. -/
def selectedLeaf (grad : Vec d→Vec d) : (k : ℕ)→Node P k Ω→Node P 0 Ω
  | 0,v => v
  | k+1,v => selectedLeaf grad k (v.out grad 0)

theorem selected_leaf_mem (grad : Vec d→Vec d) (k : ℕ) (v : Node P k Ω) :
    selectedLeaf grad k v∈terminalNodes grad k v := by
  induction k with
  | zero => simp [selectedLeaf,terminalNodes]
  | succ k ih =>
    exact List.mem_flatMap.mpr ⟨v.out grad 0,v.out_mem grad 0 (fun _=>rfl),ih (v.out grad 0)⟩

theorem selected_leaf_task (grad : Vec d→Vec d) (k : ℕ) (v : Node P k Ω) :
    (selectedLeaf grad k v).cfg.task=v.cfg.task := by
  induction k with
  | zero => rfl
  | succ k ih => exact (ih (v.out grad 0)).trans rfl

/-- The identified selected raw leaf is the value returned by the
executed decoder, not the terminal comparison center. -/
theorem selected_leaf_raw_output (grad : Vec d→Vec d) (k : ℕ) (v : Node P k Ω)
    (h : v.cfg.task=.decode) (ω : Ω) :
    (visit (Precision.q A K) (Precision.bits A K s) grad (v.points ω).noise k
      (v.points ω).raw).output=some (((selectedLeaf grad k v).points ω).raw.row.center) := by
  induction k with
  | zero => exact (decoder_terminal _ _ grad _ _ ((v.points ω).task.trans h)).1
  | succ k ih =>
    rw [visit,ite_eq_left ((v.points ω).task.trans h)]
    change (visit (Precision.q A K) (Precision.bits A K s) grad (v.points ω).noise k
      (outputCfg (v.points ω).raw
        (generatedTable (Precision.q A K) (Precision.bits A K s) grad
          (v.points ω).noise k (v.points ω).raw) 0)).output=_
    rw [← v.out_raw grad 0 ω]
    exact ih (v.out grad 0) h


/-- An actual reference is always an older retained row, never a forward
dependency on the table created by the caller. Its scope is unchanged. -/
theorem Node.ref_older (v : Node P (k+1) Ω) (i : Fin v.cfg.row.refs.length) :
    (v.cfg.row.refs.get i).1.1<v.cfg.scope.length ∧ (v.ref i).cfg.scope=v.cfg.scope := by
  have h := refTarget_is_refer (liveDistinct v.live).1 i
  unfold referCfg at h
  cases hh : v.cfg.scope.getRow (v.cfg.row.refs.get i).1 with
  | none => rw [hh] at h; cases h
  | some row =>
    rw [hh] at h
    exact ⟨Scope.getRow_inside (show (v.cfg.scope.getRow (v.cfg.row.refs.get i).1).isSome by rw [hh]; rfl),
      (congrArg (fun c : Config (s*A) d=>c.scope) (Option.some.inj h)).symm⟩

theorem Node.out_scope_length (v : Node P (k+1) Ω) (grad : Vec d→Vec d) (i : Clock (s*A)) :
    (v.out grad i).cfg.scope.length=v.cfg.scope.length+1 := by
  change (v.cfg.scope++[_]).length=_
  simp

theorem terminalNodes_child_subset (grad : Vec d→Vec d) (v : Node P (k+1) Ω)
    {u : Node P k Ω} (hu : u∈v.children grad) {t : Node P 0 Ω}
    (ht : t∈terminalNodes grad k u) : t∈terminalNodes grad (k+1) v :=
  List.mem_flatMap.mpr ⟨u,hu,ht⟩

/-- A single set of normalized bounds on the actual terminal dependencies
suffices for every active reference call, with no loss for tree size.
The only local analytic input here is the genuine clock-fit predicate
at its actual descendants (terminal force bounds are separate). -/
theorem active_reference_envelope [MeasurableSpace Ω] (μ : Measure Ω)
    (grad : Vec d→Vec d) (v : Node P (k+1) Ω)
    (i : Fin v.cfg.row.refs.length) (hi : (v.cfg.row.refs.get i).2≠0) (D : ℝ)
    (hClocks : let u := v.ref i; AllClocks μ P grad k u.n u.cfg u.live u.depth (u.auxStates (v.ref_task i)))
    (hLeaves : ∀ t∈terminalNodes grad (k+1) v, ∀ ht : t.cfg.task=.auxiliary,
      MemLp (nodeError P 0 t.live t.depth grad (t.auxStates ht)) 2 μ ∧
      VisitRMS.rms μ (nodeError P 0 t.live t.depth grad (t.auxStates ht))≤
        weight (Precision.q A K) 0 t.cfg*D) :
    let u := v.ref i
    let err := nodeError P k u.live u.depth grad (u.auxStates (v.ref_task i))
    MemLp err 2 μ ∧ VisitRMS.rms μ err ≤
      weight (Precision.q A K) k u.cfg*(D+(k:ℝ)*(Precision.q A K)^K) := by
  intro u err
  let b := weight (Precision.q A K) k u.cfg
  have hLeaf (w : Fin k→Clock (s*A)) :
      MemLp (leafError P grad k u.n u.cfg u.live u.depth (u.auxStates (v.ref_task i)) w) 2 μ ∧
      VisitRMS.rms μ (leafError P grad k u.n u.cfg u.live u.depth (u.auxStates (v.ref_task i)) w)≤b*D := by
    obtain ⟨t,ht,ha,he,hb⟩ := all_clock_words_covered grad k u (v.ref_task i) w
    have h := hLeaves t (terminalNodes_child_subset grad v (v.ref_mem grad i hi) ht) ha
    rw [he]
    rw [hb] at h
    exact h
  obtain ⟨hM,hB⟩ := actual_tree_envelope μ P grad (b*D) k u.n u.cfg u.live u.depth
    (u.auxStates (v.ref_task i)) hClocks hLeaf
  exact ⟨hM,hB.trans_eq (by change b*D+b*_=b*(D+_); ring)⟩


end
end ColdStartV13.VisitDependencyFamily

#print axioms ColdStartV13.VisitDependencyFamily.Node.out_signed_decoder
#print axioms ColdStartV13.VisitDependencyFamily.Node.children_progress
#print axioms ColdStartV13.VisitDependencyFamily.all_clock_words_covered

#print axioms ColdStartV13.VisitDependencyFamily.Node.raw_children_exact
#print axioms ColdStartV13.VisitDependencyFamily.selected_leaf_raw_output

#print axioms ColdStartV13.VisitDependencyFamily.Node.ref_older
#print axioms ColdStartV13.VisitDependencyFamily.active_reference_envelope
