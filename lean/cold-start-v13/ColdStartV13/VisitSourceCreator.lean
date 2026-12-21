import ColdStartV13.VisitCanonicalAuxiliary
import ColdStartV13.VisitShiftReplayMatch
import ColdStartV13.VisitControllerMeasurable

/-! Installation of the genuine same-tape reference returns in the
creator discrepancy. This proves an identity, not an approximation:
the formal correction and raw correction use the same elementary
shift draw, and all geometry comes from the actual erased state. -/
namespace ColdStartV13.VisitSourceCreator

open MeasureTheory WithLp
open ColdStartV13.VisitCanonicalAuxiliary ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitScales
open ColdStartV13.VisitShift ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitCoefficients ColdStartV13.VisitAuxClock
open ColdStartV13.VisitAuxiliaryContraction ColdStartV13.VisitRecursiveGaussian
open ColdStartV13.VisitRecursiveGaussianActual ColdStartV13.VisitAddressedComparison
open ColdStartV13.VisitDistinctReferences ColdStartV13.VisitDeterministicDraws
open ColdStartV13.VisitIgnoreGhosts ColdStartV13.VisitShiftReplayMatch
open ColdStartV13.VisitCreatorRMS ColdStartV13.VisitCoupledDiscrepancy
open ColdStartV13.VisitZeroVarianceSlots ColdStartV13.VisitShiftVariance ColdStartV13.VisitGaussianBlocks
open scoped BigOperators

noncomputable section

variable {A K s d n k : ℕ} {cfg : Config (s*A) d}

private theorem State.refs_eq (z : State cfg) : z.raw.row.refs=cfg.row.refs :=
  show (eraseCfg z.raw).row.refs=(eraseCfg cfg).row.refs from
    congrArg (fun c : Config (s*A) d => c.row.refs) z.sameShape

private theorem State.path_eq (z : State cfg) : z.raw.path=cfg.path :=
  show (eraseCfg z.raw).path=(eraseCfg cfg).path from
    congrArg (fun c : Config (s*A) d => c.path) z.sameShape

private theorem State.scope_len (z : State cfg) : z.raw.scope.length=cfg.scope.length := by
  have hLen := congrArg (fun c : Config (s*A) d => c.scope.length) z.sameShape
  change (z.raw.scope.map eraseBlock).length=(cfg.scope.map eraseBlock).length at hLen
  simpa only [List.length_map] using hLen

private theorem State.lookup_eq (z : State cfg) (a : Addr (s*A)) :
    (z.raw.scope.getRow a).map eraseRow=(cfg.scope.getRow a).map eraseRow := by
  rw [← getRow_erase,← getRow_erase]
  exact congrArg (fun c : Config (s*A) d => c.scope.getRow a) z.sameShape

private theorem State.shiftNorm_eq (z : State cfg) : shiftNorm z.raw.scope z.raw.row=shiftNorm cfg.scope cfg.row := by
  calc
    _ = shiftNorm (eraseCfg z.raw).scope (eraseCfg z.raw).row :=
      (VisitControllerMeasurable.eraseShift z.raw.scope z.raw.row).symm
    _ = shiftNorm (eraseCfg cfg).scope (eraseCfg cfg).row := by rw [z.sameShape]
    _ = _ := VisitControllerMeasurable.eraseShift cfg.scope cfg.row

private theorem State.raw_good (z : State cfg) (h : Good cfg) : Good z.raw := by
  have hCov (r r' : Stored (s*A) d) (hr : r.refs=r'.refs) (h' : cfg.scope.Covers r') : z.raw.scope.Covers r := by
    intro a ha
    rw [hr] at ha
    have ht := h' a ha
    have he := congrArg Option.isSome (State.lookup_eq z a.1)
    simp only [Option.isSome_map] at he
    exact he.trans ht
  refine ⟨⟨hCov _ _ (State.refs_eq z) h.1.1,?_⟩,?_⟩
  · rw [State.refs_eq z,State.scope_len z]
    exact h.1.2
  · intro a r hRaw
    have he := State.lookup_eq z a
    rw [hRaw,Option.map_some] at he
    cases hT : cfg.scope.getRow a with
    | none => rw [hT] at he; cases he
    | some r' =>
      rw [hT,Option.map_some] at he
      have hr : (eraseRow r).refs=(eraseRow r').refs :=
        congrArg (fun v : Stored (s*A) d => v.refs) (Option.some.inj he)
      change r.refs=r'.refs at hr
      obtain ⟨hcov,hlen⟩ := h.2 a r' hT
      exact ⟨hCov r r' hr hcov,by rw [hr,State.scope_len z]; exact hlen⟩

/-- Subtract the formal stored correction, then normalize. Erasing
centers cannot alter either the innovation coefficient or any old
reference term. -/
theorem standardized_shift_shape (z : State cfg) (q : ℝ) (k : ℕ)
    (C Q : Addr (s*A) → Vec d) :
    shiftStandardization q z.noise k z.raw C Q = shiftStandardization q z.noise k cfg C Q := by
  unfold shiftStandardization shiftWith correction shiftNoise
  rw [State.refs_eq z,State.radius z,State.speed z,State.shiftNorm_eq z,State.path_eq z]

private def addressLatent (cfg : Config (s*A) d) (R : Fin cfg.row.refs.length→Space d)
    (a : Addr (s*A)) : Space d := by
  classical
  exact if h : ∃ j, (cfg.row.refs.get j).1=a then R h.choose else 0

private theorem addressLatent_get (live : Live A K s d n cfg) (R : Fin cfg.row.refs.length→Space d)
    (i : Fin cfg.row.refs.length) : addressLatent cfg R (cfg.row.refs.get i).1=R i := by
  classical
  let h : ∃ j, (cfg.row.refs.get j).1=(cfg.row.refs.get i).1 := ⟨i,rfl⟩
  unfold addressLatent
  rw [dite_eq_left h]
  exact congrArg R (ref_edge_injective (liveDistinct live).2
    (congrArg (Edge.reference (p:=s*A)) h.choose_spec))

def storedForce (P : Parameters A K s d) (cfg : Config (s*A) d) (h : History (s*A) d)
    (a : Addr (s*A)) : Vec d :=
  match cfg.scope.getRow a with
  | some r => (P.prior.force A K r.radius (h.2 a)).ofLp
  | none => 0

def scopedReturn (P : Parameters A K s d) (k : ℕ) (live : Live A K s d n cfg)
    (hDepth : n+(k+1)+1=K/2) (z : State cfg) : Addr (s*A)→Vec d :=
  centeredReference cfg (ForceTree.noiseVariance (outputWeight (s*A)) k)
    (storedForce P cfg z.comparison)
    (addressLatent cfg (replayRef P.model P.large P.grid P.dyadic P.cutoff k n live hDepth z.comparison z.replay))

private theorem refTarget_row (live : Live A K s d n cfg) (i : Fin cfg.row.refs.length) :
    cfg.scope.getRow (cfg.row.refs.get i).1=some (refTarget (liveDistinct live).1 i).row := by
  have h := refTarget_is_refer (liveDistinct live).1 i
  unfold referCfg at h
  cases ht : cfg.scope.getRow (cfg.row.refs.get i).1 with
  | none => rw [ht] at h; cases h
  | some row =>
    rw [ht] at h
    have he := Option.some.inj h
    exact congrArg some (congrArg (fun c : Config (s*A) d => c.row) he)

theorem scoped_return_eq_canonical (P : Parameters A K s d) (k : ℕ) (live : Live A K s d n cfg)
    (hDepth : n+(k+1)+1=K/2) (z : State cfg) (i : Fin cfg.row.refs.length)
    (hi : (cfg.row.refs.get i).2≠0) :
    let hc := Live.reference live (cfg.row.refs.get i).1 (refTarget_is_refer (liveDistinct live).1 i)
      (by omega : n+1<K/2)
    (toLp 2 (scopedReturn P k live hDepth z (cfg.row.refs.get i).1) : Space d)=
      canonicalReturn P k hc (by omega) (referenceHistory (cfg.row.refs.get i).1 z.comparison) z.replay := by
  intro hc
  rw [canonical_reference_install P k live hDepth _ _ i hi]
  unfold scopedReturn centeredReference
  rw [refTarget_row live i,addressLatent_get live]
  unfold storedForce
  rw [refTarget_row live i]
  simp only [WithLp.toLp_add,WithLp.toLp_smul,WithLp.toLp_ofLp]
  rfl

/-- Exact equality of the source old-column comparison shift and the
normalized replay coordinate, including terminal reference variance. -/
theorem actual_creator_normalized_shift (P : Parameters A K s d) (k : ℕ)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2) (z : State cfg) :
    (toLp 2 (shiftStandardization (Precision.q A K) z.noise k z.raw
      (scopedReturn P k live hDepth z) (storedForce P cfg z.comparison)) : Space d)=
      (localPair P k live hDepth z.comparison z.replay).1 := by
  let q := Precision.q A K
  let R₀ := R q (cfg.row.radius*cfg.row.speed)
  obtain ⟨hr,_,_,_,hR,_,hR1,_⟩ := live_geometry live P.large P.grid P.dyadic P.cutoff
  change 0<R₀ at hR
  change R₀≤1/2 at hR1
  have hE : endpoint R₀≠0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hShift := (decoder_aux_same_reads z.raw z.auxiliary z.sameShape z.cache z.tape).1
  rw [State.path_eq z] at hShift
  rw [standardized_shift_shape z]
  unfold scopedReturn
  rw [replay_matches_standardized_shift q k cfg z.noise _ _ hr.ne' hE]
  change referenceProjection q k cfg
    (packingWithFirst ((toLp 2 (z.noise cfg.path .shift) : Space d),
      fun j => addressLatent cfg
        (replayRef P.model P.large P.grid P.dyadic P.cutoff k n live hDepth z.comparison z.replay)
        (cfg.row.refs.get j).1)) = _
  simp_rw [addressLatent_get live]
  rw [show (toLp 2 (z.noise cfg.path .shift) : Space d)=z.replay (.inl (cfg.path,.shift)) from hShift]
  rfl

def newCenter (P : Parameters A K s d) (k : ℕ) (live : Live A K s d n cfg)
    (hDepth : n+(k+1)+1=K/2) (z : State cfg) : Cube (s*A)→Space d :=
  P.model.comparison live (z.comparison,localPair P k live hDepth z.comparison z.replay)

def newForce (P : Parameters A K s d) (k : ℕ) (live : Live A K s d n cfg)
    (hDepth : n+(k+1)+1=K/2) (z : State cfg) (i : Cube (s*A)) : Vec d :=
  (P.prior.force A K (cubeWidth (Precision.q A K) (Precision.bits A K s) cfg i)
    (newCenter P k live hDepth z i)).ofLp

private theorem sum_list_vec {m : ℕ} (f : Fin m→Vec d) :
    ((List.finRange m).map f).sum=∑ i,f i := (Fin.sum_univ_def f).symm

private theorem sum_flatMap_vec {I J : Type*} (xs : List I) (ys : I→List J) (f : J→Vec d) :
    ((xs.flatMap ys).map f).sum=(xs.map fun i => ((ys i).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,ih]

private theorem sum_cube_vec (f : Cube (s*A)→Vec d) :
    ((allCube (s*A)).map f).sum=∑ i,f i := by
  simp only [allCube,sum_flatMap_vec,List.map_map,Function.comp_def,sum_list_vec,Cube,Fintype.sum_prod_type]

/-- The signed comparison center used in the executed-row identity
is exactly the canonical implicit row, not a chosen surrogate. -/
theorem new_center_matches_local (P : Parameters A K s d) (k : ℕ)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2) (z : State cfg)
    (i : Cube (s*A)) :
    let v := localPair P k live hDepth z.comparison z.replay
    (newCenter P k live hDepth z i).ofLp =
      localComparisonCenter (Precision.q A K) (Precision.bits A K s) z.raw
        z.comparison.1.ofLp v.1.ofLp v.2.ofLp (newForce P k live hDepth z) i := by
  intro v
  let q := Precision.q A K
  let L : ℝ := Precision.bits A K s
  have h := actual_comparison_equation P.large P.grid P.dyadic P.cutoff
    live P.prior (z.comparison,v) i
  change newCenter P k live hDepth z i = localRightSide (K:=K) (cfg:=cfg) (z.comparison,v) i+
    ∑ j, cubeMatrix q L cfg i j • P.prior.force A K (cubeWidth q L cfg j)
      (newCenter P k live hDepth z j) at h
  rw [h]
  simp only [WithLp.ofLp_add,WithLp.ofLp_sum,WithLp.ofLp_smul]
  unfold localRightSide localComparisonCenter localNewCorrection
  rw [sum_cube_vec,(State.radius z),(State.speed z)]
  rfl

variable {Ω : Type*}

/-- The source Creator record on the literal raw/signed auxiliary
configuration. Its reference error is a true child call error. -/
def instantiateCreator (P : Parameters A K s d) (k : ℕ)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (grad : Vec d→Vec d) (states : Ω→State cfg) :
    Creator (Ω:=Ω) (s*A) d (Precision.q A K) (Precision.bits A K s) k where
  cfg := fun ω => (states ω).raw
  noise := fun ω => (states ω).noise
  grad := grad
  good := fun ω => State.raw_good (states ω) (liveDistinct live).1
  radius := cfg.row.radius
  speed := cfg.row.speed
  radius_eq := fun ω => (states ω).radius
  speed_eq := fun ω => (states ω).speed
  refs := cfg.row.refs
  refs_eq := fun ω => State.refs_eq (states ω)
  x := fun ω => (states ω).comparison.1.ofLp
  Q := fun ω => storedForce P cfg (states ω).comparison
  Qnext := fun ω => newForce P k live hDepth (states ω)
  idealRef := fun ω => scopedReturn P k live hDepth (states ω)

theorem installed_creator_reference_error (P : Parameters A K s d) (k : ℕ)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (grad : Vec d→Vec d) (states : Ω→State cfg) (ω : Ω)
    (i : Fin cfg.row.refs.length) (hi : (cfg.row.refs.get i).2≠0) :
    let z := states ω
    let w := z.reference live i
    let hc := Live.reference live (cfg.row.refs.get i).1 (refTarget_is_refer (liveDistinct live).1 i)
      (by omega : n+1<K/2)
    referenceError (instantiateCreator P k live hDepth grad states) i ω =
      (toLp 2 ((visit (Precision.q A K) (Precision.bits A K s) grad w.noise k w.raw).value) : Space d) -
        canonicalReturn P k hc (by omega) w.comparison w.replay := by
  intro z w hc
  have h := installed_reference_return z P live hDepth grad i hi
  rw [← h]
  unfold referenceError instantiateCreator
  rw [WithLp.toLp_sub,scoped_return_eq_canonical P k live hDepth (states ω) i hi]
  exact congrArg (fun x : Space d => (toLp 2 (refValue (Precision.q A K) (Precision.bits A K s)
    grad z.noise k z.raw (cfg.row.refs.get i).1) : Space d)-x)
    (canonical_reference_install P k live hDepth z.comparison z.replay i hi)

/-- Creator error at the new stored node is its actual corrected
raw center minus the true canonical center on the same tape. -/
theorem installed_creator_childDelta (P : Parameters A K s d) (k : ℕ)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (grad : Vec d→Vec d) (states : Ω→State cfg) (ω : Ω) (i : Cube (s*A)) :
    let z := states ω
    let y := actualGrid (Precision.q A K) (Precision.bits A K s) grad z.noise k z.raw i
    childDelta (instantiateCreator P k live hDepth grad states) i ω =
      (toLp 2 (formalCenter y (extendedForce z.raw.scope.length
        (storedForce P cfg z.comparison) (newForce P k live hDepth z))) : Space d) -
          newCenter P k live hDepth z i := by
  intro z y
  let q := Precision.q A K
  let L : ℝ := Precision.bits A K s
  let v := localPair P k live hDepth z.comparison z.replay
  have hW : shiftStandardization q z.noise k z.raw (scopedReturn P k live hDepth z)
      (storedForce P cfg z.comparison)=v.1.ofLp :=
    congrArg (WithLp.ofLp (p:=2)) (actual_creator_normalized_shift P k live hDepth z)
  have hG : readGain z.noise z.raw=v.2.ofLp :=
    congrArg (WithLp.ofLp (p:=2)) (z.startGain P live hDepth)
  unfold childDelta instantiateCreator
  dsimp only
  rw [WithLp.toLp_sub,hW,hG,← new_center_matches_local P k live hDepth z i,WithLp.toLp_ofLp]

end
end ColdStartV13.VisitSourceCreator

#print axioms ColdStartV13.VisitSourceCreator.scoped_return_eq_canonical
#print axioms ColdStartV13.VisitSourceCreator.actual_creator_normalized_shift
#print axioms ColdStartV13.VisitSourceCreator.installed_creator_reference_error
#print axioms ColdStartV13.VisitSourceCreator.installed_creator_childDelta
