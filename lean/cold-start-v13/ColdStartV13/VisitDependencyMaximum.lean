import ColdStartV13.VisitDependencyFamily
import ColdStartV13.VisitSourceCreator
import ColdStartV13.VisitDriverReadout

/-! Source root and finite-maximum bridges for the literal mixed decoder
and auxiliary dependency tree. No pointwise fitting estimate is used. -/
namespace ColdStartV13.VisitDependencyMaximum

open MeasureTheory WithLp
open ColdStartV13.VisitDependencyFamily ColdStartV13.VisitCanonicalAuxiliary
open ColdStartV13.VisitCanonicalTreeEnvelope ColdStartV13.VisitRecursiveGaussian
open ColdStartV13.VisitController ColdStartV13.VisitStorageBridge ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitDecoderRayReplay ColdStartV13.VisitDecoderTapeLaw
open ColdStartV13.VisitDecoderArithmeticCore ColdStartV13.VisitCoupledDiscrepancy
open ColdStartV13.VisitSourceCreator ColdStartV13.VisitProjectionCache
open ColdStartV13.VisitScheduledDriver ColdStartV13.VisitDriverReadout
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitScales ColdStartV13.VisitWeightedMaximum
open ColdStartV13.VisitScheduledAccuracy ColdStartV13.VisitRMS
open ColdStartV13.VisitErrorWeights ColdStartV13.VisitAuxiliaryContraction
open scoped BigOperators

noncomputable section

variable {A K s d k m : ℕ} {Ω : Type*} {P : Parameters A K s d}

abbrev params (S : Setup A K s d m) : Parameters A K s d :=
  ⟨S.prior,S.large,S.grid,S.dyadic,S.cutoff⟩

/-- The actual implicit signed root differs from the raw root by its
literal stored-force correction, for every root clock row. -/
theorem root_row_corrected (S : Setup A K s d m) (x z : Space d) (i : Clock (s*A)) :
    let c := geometry A K s d 0
    let h := rootHistory S x z
    toLp 2 (formalCenter (initialStored x.ofLp z.ofLp i)
      (VisitSourceCreator.storedForce (params S) c h))=S.frame.rootSolve x z i := by
  intro c h
  have hpF : S.frame.force=S.prior.force A K := by
    unfold Setup.frame ComparisonTableBounds.scheduledFrame
    generalize ComparisonTableBounds.scheduled_row_inputs S.large S.grid S.dyadic S.cutoff=hh
    rcases hh with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hf (j : Clock (s*A)) : VisitSourceCreator.storedForce (params S) c h (0,Sum.inl j)=
      ((S.frame).force (rootRadius (s*A) j) (S.frame.rootSolve x z j)).ofLp := by
    change (match c.scope.getRow (0,Sum.inl j) with
      | some row => (S.prior.force A K row.radius (h.2 (0,Sum.inl j))).ofLp
      | none => 0)=_
    rw [hpF]
    have hc : c.scope.getRow (0,Sum.inl j)=some (initialStored (0:Vec d) 0 j) := by
      rfl
    rw [hc]
    rfl
  have he : toLp 2 (correction (initialStored x.ofLp z.ofLp i)
      (VisitSourceCreator.storedForce (params S) c h)) =
      ∑ j, rootMatrix (s*A) i j • S.frame.force (rootRadius (s*A) j) (S.frame.rootSolve x z j) := by
    unfold correction
    simp only [initialStored,← List.ofFn_eq_map,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
      WithLp.toLp_sum,WithLp.toLp_smul,hf,WithLp.toLp_ofLp,rootMatrix]
  rw [formalCenter,WithLp.toLp_add,he,S.frame.rootSolve_eq x z i]
  rfl

def currentError (P : Parameters A K s d) {cfg : Config (s*A) d} (z : Point cfg) : Space d :=
  toLp 2 (formalCenter z.raw.row (VisitSourceCreator.storedForce P cfg z.signed))-z.signed.1

def scopeError (P : Parameters A K s d) {cfg : Config (s*A) d}
    (z : Point cfg) (a : Addr (s*A)) : Space d :=
  match z.raw.scope.getRow a with
  | some row => toLp 2 (formalCenter row (VisitSourceCreator.storedForce P cfg z.signed))-z.signed.2 a
  | none => 0

theorem source_root_current_zero (S : Setup A K s d m) (x : Space d) (ω : Realization d) :
    currentError (params S) ((sourceRoot S x).points ω)=0 := by
  unfold currentError
  let t := readDecoderTape (p:=s*A) (k:=m) ω
  change toLp 2 (formalCenter (initialStored x.ofLp (t .root).ofLp (firstRoot (s*A)))
    (VisitSourceCreator.storedForce (params S) (geometry A K s d 0) (rootHistory S x (t .root)))) -
    S.frame.rootSolve x (t .root) (firstRoot (s*A))=0
  rw [root_row_corrected,sub_self]

theorem source_root_scope_zero (S : Setup A K s d m) (x : Space d) (ω : Realization d)
    (a : Addr (s*A)) :
    scopeError (params S) ((sourceRoot S x).points ω) a=0 := by
  let t := readDecoderTape (p:=s*A) (k:=m) ω
  change (match (initialScope x.ofLp (t .root).ofLp).getRow a with
    | some row => toLp 2 (formalCenter row (VisitSourceCreator.storedForce (params S)
      (geometry A K s d 0) (rootHistory S x (t .root))))-(rootHistory S x (t .root)).2 a
    | none => 0)=0
  obtain ⟨j,i⟩ := a
  cases j with
  | zero =>
    cases i with
    | inl i =>
      change toLp 2 (formalCenter (initialStored x.ofLp (t .root).ofLp i)
        (VisitSourceCreator.storedForce (params S) (geometry A K s d 0) (rootHistory S x (t .root)))) -
        S.frame.rootSolve x (t .root) i=0
      rw [root_row_corrected,sub_self]
    | inr i => rfl
  | succ j => rfl

/-- The true raw selected leaf is exactly the production decoder's
pre-smoothing output. Its source tape is not resampled here. -/
theorem source_selected_bareLeaf (S : Setup A K s d m) (grad : Vec d→Vec d)
    (x : Space d) (ω : Realization d) :
    bareLeaf (p:=s*A) (Precision.q A K) (Precision.bits A K s) m grad x ω =
      toLp 2 (((selectedLeaf grad m (sourceRoot S x)).points ω).raw.row.center) := by
  let v := sourceRoot S x
  have hl := selected_leaf_raw_output grad m v (show v.cfg.task=.decode from rfl) ω
  rw [bareLeaf_eq_tapeLeaf]
  unfold tapeLeaf
  change toLp 2 ((visit (Precision.q A K) (Precision.bits A K s) grad (v.points ω).noise m
      (v.points ω).raw).output.getD 0)=_
  rw [hl]
  rfl

/-- Finite indexing of the genuine terminal gradient calls only.
The selected decoder position is separately indexed by selectedLeaf. -/
abbrev AuxIndex (grad : Vec d→Vec d) (v : Node P k Ω) :=
  {i : Fin (terminalNodes grad k v).length // ((terminalNodes grad k v).get i).cfg.task=.auxiliary}

def auxNode (grad : Vec d→Vec d) (v : Node P k Ω) (i : AuxIndex grad v) : Node P 0 Ω :=
  (terminalNodes grad k v).get i.1

theorem auxIndex_of_mem (grad : Vec d→Vec d) (v : Node P k Ω)
    (t : Node P 0 Ω) (ht : t∈terminalNodes grad k v) (ha : t.cfg.task=.auxiliary) :
    ∃ i : AuxIndex grad v, auxNode grad v i=t := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ht
  exact ⟨⟨i,hi.symm ▸ ha⟩,hi⟩

theorem active_ref_has_aux_leaf (grad : Vec d→Vec d) (v : Node P (k+1) Ω)
    (i : Fin v.cfg.row.refs.length) (hi : (v.cfg.row.refs.get i).2≠0) :
    Nonempty (AuxIndex grad v) := by
  let u := v.ref i
  let t := selectedLeaf grad k u
  have ha : t.cfg.task=.auxiliary := (selected_leaf_task grad k u).trans (v.ref_task i)
  have hm : t∈terminalNodes grad (k+1) v :=
    terminalNodes_child_subset grad v (v.ref_mem grad i hi) (selected_leaf_mem grad k u)
  obtain ⟨j,_⟩ := auxIndex_of_mem grad v t hm ha
  exact ⟨j⟩

variable [MeasurableSpace Ω]

def auxError (grad : Vec d→Vec d) (v : Node P k Ω) (i : AuxIndex grad v) : Ω→Space d :=
  let t := auxNode grad v i
  nodeError P 0 t.live t.depth grad (t.auxStates i.2)

def globalMaximum (μ : Measure Ω) (grad : Vec d→Vec d) (v : Node P k Ω)
    [Nonempty (AuxIndex grad v)] : ℝ :=
  terminalMaximum (fun i : AuxIndex grad v=>weight (Precision.q A K) 0 (auxNode grad v i).cfg)
    (fun i=>rms μ (auxError grad v i))

omit [MeasurableSpace Ω] in
theorem aux_error_eq (grad : Vec d→Vec d) (v : Node P k Ω) (i : AuxIndex grad v)
    (t : Node P 0 Ω) (ha : t.cfg.task=.auxiliary) (he : auxNode grad v i=t) :
    auxError grad v i=nodeError P 0 t.live t.depth grad (t.auxStates ha) := by
  subst t
  rfl

/-- The actual graph maximum controls all active reference children,
including those from the decoder itself. The local fit at auxiliary
descendants is still explicit; no boundedness assumption for the
numerical returns themselves is needed. -/
theorem reference_bound_from_global_max (μ : Measure Ω) (grad : Vec d→Vec d)
    (v : Node P (k+1) Ω) [Nonempty (AuxIndex grad v)]
    (i : Fin v.cfg.row.refs.length) (hi : (v.cfg.row.refs.get i).2≠0)
    (hClocks : let u := v.ref i; AllClocks μ P grad k u.n u.cfg u.live u.depth (u.auxStates (v.ref_task i)))
    (hMem : ∀ j, MemLp (auxError grad v j) 2 μ) :
    let u := v.ref i
    let err := nodeError P k u.live u.depth grad (u.auxStates (v.ref_task i))
    MemLp err 2 μ ∧ rms μ err≤weight (Precision.q A K) k u.cfg*(globalMaximum μ grad v+1) := by
  intro u err
  let q := Precision.q A K
  let D := globalMaximum μ grad v
  have hLeaves (t : Node P 0 Ω) (ht : t∈terminalNodes grad (k+1) v) (ha : t.cfg.task=.auxiliary) :
      MemLp (nodeError P 0 t.live t.depth grad (t.auxStates ha)) 2 μ ∧
      rms μ (nodeError P 0 t.live t.depth grad (t.auxStates ha))≤weight q 0 t.cfg*D := by
    obtain ⟨j,hj⟩ := auxIndex_of_mem grad v t ht ha
    rw [← aux_error_eq grad v j t ha hj]
    have hGeo := live_geometry t.live P.large P.grid P.dyadic P.cutoff
    have hb : 0<weight q 0 t.cfg := by
      change 0<outputs q 0 (t.cfg.row.radius*t.cfg.row.speed)
      rw [outputs_zero]
      exact mul_pos hGeo.1 (by linarith [hGeo.2.2.1])
    have h := terminalMaximum_ge
      (fun j : AuxIndex grad v=>weight q 0 (auxNode grad v j).cfg)
      (fun j=>rms μ (auxError grad v j)) j
    rw [hj] at h
    exact ⟨hMem j,((div_le_iff₀ hb).mp h).trans_eq (mul_comm _ _)⟩
  obtain ⟨hM,hB⟩ := active_reference_envelope μ grad v i hi D hClocks hLeaves
  have hV := VisitCoefficients.fixed_parameters P.large P.grid P.dyadic P.cutoff
  have hK : k≤K := by have := u.depth; omega
  have hR := all_clock_residuals_le_one hV.q_range.1 hV.q_range.2 hK
  have hGeo := live_geometry u.live P.large P.grid P.dyadic P.cutoff
  have hW : 0≤weight q k u.cfg :=
    outputs_nonneg _ _ (mul_nonneg hGeo.1.le (by linarith [hGeo.2.2.1]))
  exact ⟨hM,hB.trans (mul_le_mul_of_nonneg_left (add_le_add_right hR D) hW)⟩

end
end ColdStartV13.VisitDependencyMaximum

#print axioms ColdStartV13.VisitDependencyMaximum.source_root_current_zero
#print axioms ColdStartV13.VisitDependencyMaximum.source_root_scope_zero
#print axioms ColdStartV13.VisitDependencyMaximum.source_selected_bareLeaf
#print axioms ColdStartV13.VisitDependencyMaximum.reference_bound_from_global_max
