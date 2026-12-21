import ColdStartV13.VisitCreatorScheduledStep
import ColdStartV13.VisitCanonicalTreeEnvelope

/-! Cumulative creator error budgets on actual coupled controller scope.
References do not spend a budget. Outputs pay a new budget only for
the created cube rows, not for the previously retained addresses. -/
namespace ColdStartV13.VisitCreatorScopeBudget

open MeasureTheory
open ColdStartV13.VisitCanonicalAuxiliary ColdStartV13.VisitCreatorAncestry
open ColdStartV13.VisitCreatorScheduledStep ColdStartV13.VisitSourceCreator
open ColdStartV13.VisitCanonicalTreeEnvelope ColdStartV13.VisitReferenceBirthWeight
open ColdStartV13.VisitRecursiveGaussian ColdStartV13.VisitDistinctReferences
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitScales
open ColdStartV13.VisitShift ColdStartV13.VisitStorageBridge ColdStartV13.VisitAuxiliaryContraction
open ColdStartV13.VisitErrorWeights ColdStartV13.VisitCreatorRMS ColdStartV13.VisitCoupledDiscrepancy
open ColdStartV13.VisitRMS ColdStartV13.VisitArrayConditioning
open scoped BigOperators ENNReal

noncomputable section
variable {A K s d n k : ℕ} {cfg : Config (s*A) d}
variable {Ω : Type*} [MeasurableSpace Ω]

def charge (q : ℝ) (n : ℕ) (E b : ℝ) : ℝ := b*((n:ℝ)*(q^50)⁻¹*E)

structure Budget (μ : Measure Ω) (P : Parameters A K s d) (n k : ℕ)
    (states : Ω→State cfg) (E : ℝ) : Prop where
  current : MemLp (fun ω => currentError P (states ω)) 2 μ ∧
    rms μ (fun ω => currentError P (states ω))≤
      charge (Precision.q A K) n E (weight (Precision.q A K) k cfg)
  stored : ∀ a row, cfg.scope.getRow a=some row →
    MemLp (fun ω => scopeError P (states ω) a) 2 μ ∧
    rms μ (fun ω => scopeError P (states ω) a)≤
      charge (Precision.q A K) n E (outputs (Precision.q A K) k (tau row))

private theorem charge_mono {q E b b' : ℝ} {n n' : ℕ}
    (hE : 0≤E) (hb : 0≤b) (hbb : b≤b') (hn : n≤n') :
    charge q n E b≤charge q n' E b' := by
  unfold charge
  have hn' : (n:ℝ)≤n' := by exact_mod_cast hn
  have hb' := hb.trans hbb
  gcongr

private theorem charge_step {q E b b' : ℝ} {n : ℕ}
    (hE : 0≤E) (hb : 0≤b) (hbb : b≤b') :
    charge q n E b+(q^50)⁻¹*b*E≤charge q (n+1) E b' := by
  have h := charge_mono (q:=q) hE hb hbb (le_refl (n+1))
  refine le_trans (le_of_eq ?_) h
  unfold charge
  push_cast
  ring

private theorem stored_weight_pos_mono (P : Parameters A K s d) (live : Live A K s d n cfg)
    {a : Addr (s*A)} {row : Stored (s*A) d} (h : cfg.scope.getRow a=some row) :
    let q := Precision.q A K
    0≤outputs q (k+1) (tau row) ∧ outputs q (k+1) (tau row)≤outputs q k (tau row) := by
  intro q
  let V₀ := VisitCoefficients.fixed_parameters P.large P.grid P.dyadic P.cutoff
  obtain ⟨hq,hq2⟩ := V₀.q_range
  obtain ⟨hr,_,hδ,hcap,_⟩ := ((live.ready V₀ (by have h := P.large; omega)).stored _ _ h).shape.bounds hq hq2
  have ht : 0<tau row := mul_pos hr (by linarith)
  exact ⟨outputs_nonneg q _ ht.le,outputs_time_anti hq hq2 ht hcap (Nat.le_succ k)⟩

/-- An actual reference reuses its birth bound. In the new depth the
all-output terminal scale only increases, so no new loss is charged. -/
theorem reference_budget (μ : Measure Ω) (P : Parameters A K s d)
    (live : Live A K s d n cfg) (states : Ω→State cfg) {E : ℝ}
    (hE : 0≤E) (H : Budget μ P n (k+1) states E) (i : Fin cfg.row.refs.length) :
    Budget μ P (n+1) k (fun ω => (states ω).reference live i) E := by
  let q := Precision.q A K
  let a := (cfg.row.refs.get i).1
  let c := refTarget (liveDistinct live).1 i
  have hRefer := refTarget_is_refer (liveDistinct live).1 i
  have he : cfg.scope.getRow a=some c.row := by
    change referCfg cfg a=some c at hRefer
    unfold referCfg at hRefer
    cases hs : cfg.scope.getRow a with
    | none => rw [hs] at hRefer; cases hRefer
    | some r =>
      rw [hs] at hRefer
      exact congrArg some (congrArg (fun c : Config (s*A) d => c.row) (Option.some.inj hRefer))
  have hScope : c.scope=cfg.scope := by
    change referCfg cfg a=some c at hRefer
    unfold referCfg at hRefer
    rw [he] at hRefer
    exact (congrArg (fun c : Config (s*A) d => c.scope) (Option.some.inj hRefer)).symm
  refine ⟨?_,?_⟩
  · have hEq : (fun ω => currentError P ((states ω).reference live i))=
        fun ω => scopeError P (states ω) a := funext fun ω => reference_current P (states ω) live i
    rw [hEq]
    have h := H.stored a c.row he
    have hw := stored_weight_pos_mono (k:=k) P live he
    exact ⟨h.1,h.2.trans (charge_mono hE hw.1 hw.2 (Nat.le_succ n))⟩
  · intro b row hFind
    change c.scope.getRow b=some row at hFind
    rw [hScope] at hFind
    have hEq : (fun ω => scopeError P ((states ω).reference live i) b)=
        fun ω => scopeError P (states ω) b := funext fun ω => reference_scope P (states ω) live i b
    rw [hEq]
    have h := H.stored b row hFind
    have hw := stored_weight_pos_mono (k:=k) P live hFind
    exact ⟨h.1,h.2.trans (charge_mono hE hw.1 hw.2 (Nat.le_succ n))⟩

private def block (table : Cube (s*A)→Stored (s*A) d) : Key (s*A)→Option (Stored (s*A) d) :=
  Sum.elim (fun _ => none) (some ∘ table)

/-- The exact update of the whole scope budget. Every new grid row
gets one real weighted creator increment, and all previous addresses
stay valid without requiring another error estimate. -/
theorem output_budget (μ : Measure Ω) (P : Parameters A K s d)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (grad : Vec d→Vec d) (states : Ω→State cfg) {E : ℝ}
    (hE : 0≤E) (H : Budget μ P n (k+1) states E) (i : Clock (s*A))
    (hRefs : ∀ j : Fin cfg.row.refs.length, (cfg.row.refs.get j).2≠0 →
      MemLp (referenceError (instantiateCreator P k live hDepth grad states) j) 2 μ ∧
      rms μ (referenceError (instantiateCreator P k live hDepth grad states) j)≤
        weight (Precision.q A K) k (refTarget (liveDistinct live).1 j)*E) :
    Budget μ P (n+1) k (fun ω => (states ω).output P live hDepth grad i) E := by
  let q := Precision.q A K
  let L : ℝ := Precision.bits A K s
  let τ := tau cfg.row
  let R₀ := R q τ
  let b := weight q (k+1) cfg
  let C := instantiateCreator P k live hDepth grad states
  let T := gridRows q L cfg 0 0
  let c := outTarget (A:=A) (K:=K) cfg i
  let V₀ := VisitCoefficients.fixed_parameters P.large P.grid P.dyadic P.cutoff
  obtain ⟨hq,hq2⟩ := V₀.q_range
  obtain ⟨hr,_,hδ,hcap,hR,_,hR1,hL⟩ := live_geometry live P.large P.grid P.dyadic P.cutoff
  have ht : 0<τ := by unfold τ tau; positivity
  have hb : 0≤b := outputs_nonneg q _ ht.le
  have hBirth (j : Cube (s*A)) :
      MemLp (childDelta C j) 2 μ ∧ rms μ (childDelta C j)≤charge q (n+1) E b := by
    obtain ⟨hm,hc⟩ := actual_created_rms μ P live hDepth grad states hE j H.current.1 hRefs
    exact ⟨hm,hc.trans ((add_le_add H.current.2 le_rfl).trans (charge_step hE hb le_rfl))⟩
  refine ⟨?_,?_⟩
  · have hEq : (fun ω => currentError P ((states ω).output P live hDepth grad i))=
        childDelta C (outIndex i) := funext (fun ω=>output_current_created P live hDepth grad states ω i)
    have hb' : weight q k c=b := output_weight_eq P live i
    change MemLp (fun ω => currentError P ((states ω).output P live hDepth grad i)) 2 μ ∧
      rms μ (fun ω => currentError P ((states ω).output P live hDepth grad i))≤charge q (n+1) E (weight q k c)
    rw [hEq,hb']
    exact hBirth (outIndex i)
  · intro b' row hFind
    change Scope.getRow (cfg.scope++[block T]) b'=some row at hFind
    by_cases hi : b'.1<cfg.scope.length
    · rw [Scope.getRow_append_of_inside _ _ _ hi] at hFind
      have hEq : (fun ω => scopeError P ((states ω).output P live hDepth grad i) b') =
          (fun ω => scopeError P (states ω) b') :=
        funext fun ω=>output_scope_older P (states ω) live hDepth grad i hi
      rw [hEq]
      have h := H.stored b' row hFind
      have hw := stored_weight_pos_mono (k:=k) P live hFind
      exact ⟨h.1,h.2.trans (charge_mono hE hw.1 hw.2 (Nat.le_succ n))⟩
    · have hi' := Scope.getRow_inside (show (Scope.getRow (cfg.scope++[block T]) b').isSome from by rw [hFind]; rfl)
      have he : b'.1=cfg.scope.length := by simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at hi'; omega
      rcases b' with ⟨j,key⟩
      change j=cfg.scope.length at he
      subst j
      rw [Scope.getRow_append_index] at hFind
      cases key with
      | inl j => simp [block] at hFind
      | inr j =>
        have hrw : T j=row := Option.some.inj hFind
        rw [← hrw]
        have hEq : (fun ω => scopeError P ((states ω).output P live hDepth grad i)
            (cfg.scope.length,Sum.inr j))=childDelta C j :=
          funext (fun ω=>output_scope_created P live hDepth grad states ω i j)
        rw [hEq]
        have hTau : tau (T j)=V q τ := by
          have hs : 0<scale (s*A) R₀ L j := (scale_bounds hR hR1 hL j).1
          change (cfg.row.radius*scale (s*A) R₀ L j)*(V q τ/(cfg.row.radius*scale (s*A) R₀ L j))=_
          exact mul_div_cancel₀ _ (mul_pos hr hs).ne'
        have hB : b≤outputs q k (tau (T j)) := by
          have hStep := one_step hq hq2 ht hcap
          change outputs q (k+1) τ≤_
          rw [hTau,outputs_add q k 1,outputs_succ,outputs_zero]
          exact outputs_mono q k hStep.2.2.1.le
            (hStep.2.2.2.1.trans hStep.2.2.2.2.1)
        exact ⟨(hBirth j).1,(hBirth j).2.trans (charge_mono hE hb hB le_rfl)⟩

end
end ColdStartV13.VisitCreatorScopeBudget

#print axioms ColdStartV13.VisitCreatorScopeBudget.reference_budget
#print axioms ColdStartV13.VisitCreatorScopeBudget.output_budget
