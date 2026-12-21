import ColdStartV13.VisitSourceCreator
import ColdStartV13.VisitCanonicalAuxiliary

/-! Creator ancestry on actual addressed states. A reference is just a
lookup of the already created corrected center error; it is not a new
creation step. Outputs append exactly one new table, preserving every
old address and its corrected discrepancy. -/
namespace ColdStartV13.VisitCreatorAncestry

open MeasureTheory WithLp
open ColdStartV13.VisitCanonicalAuxiliary ColdStartV13.VisitSourceCreator
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitScales
open ColdStartV13.VisitRecursiveGaussian ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitDistinctReferences ColdStartV13.VisitDeterministicDraws
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoupledDiscrepancy
open ColdStartV13.VisitCreatorRMS

noncomputable section

variable {A K s d n k : ℕ} {cfg : Config (s*A) d}

def currentError (P : Parameters A K s d) (z : State cfg) : Space d :=
  toLp 2 (formalCenter z.raw.row (VisitSourceCreator.storedForce P cfg z.comparison))-z.comparison.1

def scopeError (P : Parameters A K s d) (z : State cfg) (a : Addr (s*A)) : Space d :=
  match z.raw.scope.getRow a with
  | some row => toLp 2 (formalCenter row (VisitSourceCreator.storedForce P cfg z.comparison))-z.comparison.2 a
  | none => 0

private def block (table : Cube (s*A)→Stored (s*A) d) : Key (s*A)→Option (Stored (s*A) d) :=
  Sum.elim (fun _ => none) (some ∘ table)

private theorem raw_scope_len (z : State cfg) : z.raw.scope.length=cfg.scope.length := by
  have h := congrArg (fun c : Config (s*A) d => c.scope.length) z.sameShape
  change (z.raw.scope.map eraseBlock).length=(cfg.scope.map eraseBlock).length at h
  simpa only [List.length_map] using h

/-- The old comparison forces read through the extended scope
literally coincide with their previous values. The only new lookup
values are the fitted forces at the new canonical cube centers. -/
theorem storedForce_output (P : Parameters A K s d) (z : State cfg)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (grad : Vec d→Vec d) (i : Clock (s*A)) :
    let z' := z.output P live hDepth grad i
    VisitSourceCreator.storedForce P (outTarget (A:=A) (K:=K) cfg i) z'.comparison =
      extendedForce cfg.scope.length (VisitSourceCreator.storedForce P cfg z.comparison) (newForce P k live hDepth z) := by
  intro z'
  let T := gridRows (Precision.q A K) (Precision.bits A K s) cfg 0 0
  let Y := newCenter P k live hDepth z
  funext a
  change (match (cfg.scope++[block T]).getRow a with
      | some r => (P.prior.force A K r.radius (extendCenters cfg.scope.length z.comparison.2 Y a)).ofLp
      | none => 0) =
    extendedForce cfg.scope.length (VisitSourceCreator.storedForce P cfg z.comparison) (newForce P k live hDepth z) a
  by_cases ho : a.1<cfg.scope.length
  · have hn := ne_of_lt ho
    rw [Scope.getRow_append_of_inside _ _ _ ho]
    simp only [extendCenters,extendedForce,ite_eq_right hn,VisitSourceCreator.storedForce]
    rfl
  · by_cases he : a.1=cfg.scope.length
    · rcases a with ⟨j,a|a⟩
      · change j=cfg.scope.length at he
        subst j
        rw [Scope.getRow_append_index]
        simp only [block,Sum.elim_inl,extendedForce,ite_true,VisitSourceCreator.storedForce,
          Scope.getRow_of_outside _ _ (show cfg.scope.length≤(cfg.scope.length,Sum.inl a).1 from le_rfl)]
      · change j=cfg.scope.length at he
        subst j
        rw [Scope.getRow_append_index]
        simp only [block,Sum.elim_inr,Function.comp_apply,extendCenters,extendedForce,ite_true]
        rfl
    · have hn : cfg.scope.length+1≤a.1 := by omega
      rw [Scope.getRow_of_outside _ _ (show (cfg.scope++[block T]).length≤a.1 by simpa using hn)]
      simp only [extendedForce,ite_eq_right he,VisitSourceCreator.storedForce,
        Scope.getRow_of_outside _ _ (by omega : cfg.scope.length≤a.1)]

/-- No defect grows through a reference address lookup. The target
current defect is exactly that address's already created value. -/
theorem reference_current (P : Parameters A K s d) (z : State cfg)
    (live : Live A K s d n cfg) (i : Fin cfg.row.refs.length) :
    currentError P (z.reference live i)=scopeError P z (cfg.row.refs.get i).1 := by
  let a := (cfg.row.refs.get i).1
  let zj := z.reference live i
  have h := (actual_reference_target z.raw z.sameShape live i).choose_spec.1
  change referCfg z.raw a=some zj.raw at h
  unfold referCfg at h
  cases hR : z.raw.scope.getRow a with
  | none => rw [hR] at h; cases h
  | some r =>
    rw [hR] at h
    have hr : zj.raw.row=r :=
      (congrArg (fun c : Config (s*A) d => c.row) (Option.some.inj h)).symm
    have hS := refTarget_is_refer (liveDistinct live).1 i
    unfold referCfg at hS
    cases hC : cfg.scope.getRow a with
    | none =>
      change cfg.scope.getRow (cfg.row.refs.get i).1=none at hC
      rw [hC] at hS
      cases hS
    | some rs =>
      change cfg.scope.getRow (cfg.row.refs.get i).1=some rs at hC
      rw [hC] at hS
      have hScope : (refTarget (liveDistinct live).1 i).scope=cfg.scope :=
        (congrArg (fun c : Config (s*A) d => c.scope) (Option.some.inj hS)).symm
      change toLp 2 (formalCenter zj.raw.row
          (VisitSourceCreator.storedForce P (refTarget (liveDistinct live).1 i) zj.comparison))-zj.comparison.1 =
        (match z.raw.scope.getRow a with
          | some r' => toLp 2 (formalCenter r' (VisitSourceCreator.storedForce P cfg z.comparison))-z.comparison.2 a
          | none => 0)
      rw [hr,hR]
      have hForce : VisitSourceCreator.storedForce P (refTarget (liveDistinct live).1 i) zj.comparison =
          VisitSourceCreator.storedForce P cfg z.comparison := by
        funext x
        unfold VisitSourceCreator.storedForce
        rw [hScope]
        rfl
      rw [hForce]
      rfl

/-- The reference does not alter any previously saved center or force,
including stored rows not selected by the reference address. -/
theorem reference_scope (P : Parameters A K s d) (z : State cfg)
    (live : Live A K s d n cfg) (i : Fin cfg.row.refs.length) (b : Addr (s*A)) :
    scopeError P (z.reference live i) b=scopeError P z b := by
  let a := (cfg.row.refs.get i).1
  let zj := z.reference live i
  let target := refTarget (liveDistinct live).1 i
  have h := (actual_reference_target z.raw z.sameShape live i).choose_spec.1
  change referCfg z.raw a=some zj.raw at h
  have hc : referCfg cfg a=some target := refTarget_is_refer (liveDistinct live).1 i
  have hEq (c c' : Config (s*A) d) (hFind : referCfg c a=some c') : c'.scope=c.scope := by
    unfold referCfg at hFind
    cases ht : c.scope.getRow a with
    | none => rw [ht] at hFind; cases hFind
    | some r =>
      rw [ht] at hFind
      exact (congrArg (fun c : Config (s*A) d => c.scope) (Option.some.inj hFind)).symm
  change scopeError P zj b=_
  unfold scopeError
  rw [hEq z.raw zj.raw h]
  have hForce : VisitSourceCreator.storedForce P target zj.comparison=VisitSourceCreator.storedForce P cfg z.comparison := by
    funext x
    unfold VisitSourceCreator.storedForce
    rw [hEq cfg target hc]
    rfl
  rw [hForce]
  rfl

/-- An output copy preserves the discrepancy of every older address,
including all of that row's original referenced forces. -/
theorem output_scope_older (P : Parameters A K s d) (z : State cfg)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (grad : Vec d→Vec d) (i : Clock (s*A)) {a : Addr (s*A)} (ha : a.1<cfg.scope.length) :
    scopeError P (z.output P live hDepth grad i) a=scopeError P z a := by
  let z' := z.output P live hDepth grad i
  let T := actualGrid (Precision.q A K) (Precision.bits A K s) grad z.noise k z.raw
  have hRaw : a.1<z.raw.scope.length := by rwa [raw_scope_len z]
  have hGet : z'.raw.scope.getRow a=z.raw.scope.getRow a :=
    Scope.getRow_append_of_inside _ (block T) _ hRaw
  have hForce := storedForce_output P z live hDepth grad i
  have hCenter : z'.comparison.2 a=z.comparison.2 a := by
    change extendCenters cfg.scope.length z.comparison.2 (newCenter P k live hDepth z) a=_
    rw [extendCenters,ite_eq_right (ne_of_lt ha)]
  let C := instantiateCreator P k live hDepth grad (fun _ : Unit => z)
  have hGood : Good z.raw := C.good ()
  change scopeError P z' a=_
  unfold scopeError
  rw [hGet,hCenter,hForce]
  cases hR : z.raw.scope.getRow a with
  | none => rfl
  | some r =>
    have hCorr : correction r
        (extendedForce cfg.scope.length (VisitSourceCreator.storedForce P cfg z.comparison) (newForce P k live hDepth z)) =
        correction r (VisitSourceCreator.storedForce P cfg z.comparison) := by
      unfold correction
      apply congrArg List.sum
      apply List.map_congr_left
      intro aw hw
      have hh := Scope.getRow_inside (hGood.2 a r hR |>.1 aw hw)
      rw [raw_scope_len z] at hh
      rw [extendedForce,ite_eq_right (ne_of_lt hh)]
    simp only [formalCenter,hCorr]

variable {Ω : Type*}

/-- Output creates one new stored-error column for each true cube
node, with the creator error on the original tape. -/
theorem output_scope_created (P : Parameters A K s d) (live : Live A K s d n cfg)
    (hDepth : n+(k+1)+1=K/2) (grad : Vec d→Vec d) (states : Ω→State cfg)
    (ω : Ω) (i : Clock (s*A)) (j : Cube (s*A)) :
    scopeError P ((states ω).output P live hDepth grad i) (cfg.scope.length,Sum.inr j) =
      childDelta (instantiateCreator P k live hDepth grad states) j ω := by
  let z := states ω
  let z' := z.output P live hDepth grad i
  let T := actualGrid (Precision.q A K) (Precision.bits A K s) grad z.noise k z.raw
  have hGet : z'.raw.scope.getRow (cfg.scope.length,Sum.inr j)=some (T j) := by
    change (z.raw.scope++[block T] : Scope (s*A) d).getRow (cfg.scope.length,Sum.inr j)=_
    rw [← raw_scope_len z,Scope.getRow_append_index]
    rfl
  have hCenter : z'.comparison.2 (cfg.scope.length,Sum.inr j)=newCenter P k live hDepth z j := by
    change extendCenters cfg.scope.length z.comparison.2 (newCenter P k live hDepth z)
      (cfg.scope.length,Sum.inr j)=_
    simp [extendCenters]
  change scopeError P z' (cfg.scope.length,Sum.inr j)=_
  unfold scopeError
  rw [hGet,hCenter,storedForce_output P z live hDepth grad i,
    installed_creator_childDelta P k live hDepth grad states ω j]
  rw [raw_scope_len z]

/-- The selected current corrected center of the output is the same
created error as the corresponding stored output column. The speed
overwrite does not change that row's formal center. -/
theorem output_current_created (P : Parameters A K s d) (live : Live A K s d n cfg)
    (hDepth : n+(k+1)+1=K/2) (grad : Vec d→Vec d) (states : Ω→State cfg)
    (ω : Ω) (i : Clock (s*A)) :
    currentError P ((states ω).output P live hDepth grad i) =
      childDelta (instantiateCreator P k live hDepth grad states) (outIndex i) ω := by
  let z := states ω
  let z' := z.output P live hDepth grad i
  change currentError P z'=_
  unfold currentError
  rw [storedForce_output P z live hDepth grad i,
    installed_creator_childDelta P k live hDepth grad states ω (outIndex i),raw_scope_len z]
  rfl

end
end ColdStartV13.VisitCreatorAncestry

#print axioms ColdStartV13.VisitCreatorAncestry.reference_current
#print axioms ColdStartV13.VisitCreatorAncestry.reference_scope
#print axioms ColdStartV13.VisitCreatorAncestry.output_scope_older
#print axioms ColdStartV13.VisitCreatorAncestry.output_scope_created
#print axioms ColdStartV13.VisitCreatorAncestry.output_current_created
