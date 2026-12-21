import ColdStartV13.VisitStackAuxiliaryLayerDeterminant

namespace ColdStartV13.VisitStackAuxiliaryFullLayerDeterminant
open ContinuousLinearMap
open ColdStartV13.VisitTerminalAllLayers
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1050000
variable {I S B Z : Type*} [Fintype I] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "V" => Bank S I B

def rowDet (lvl : I→ℕ) (c : I→V→Z) (f : I→Z→B≃B) (x : V) (i : I) : ℝ :=
  (fderiv ℝ (f i (c i (earlier lvl (lvl i) x))) (x.2 i)).det

/-- Determinant of the actual descendant-first complete tree.
All factors use the actual raw ancestor centres on the very same
input tape: no averaging over a different centre or source. -/
theorem actual (lvl : I→ℕ) (c : I→V→Z) (f : I→Z→B≃B)
    (hc : ∀i,ContDiff ℝ 3 (c i))
    (hf : ∀i,ContDiff ℝ 3 (fun a : Z×B=>f i a.1 a.2))
    (hi : ∀i,ContDiff ℝ 3 (fun a : Z×B=>(f i a.1).symm a.2)) (k : ℕ) (x : V) :
    (fderiv ℝ (full lvl c f k) x).det=(∏i,if lvl i<k then rowDet lvl c f x i else 1) := by
  induction k generalizing x with
  | zero =>
    change (fderiv ℝ (id : V→V) x).det=_
    rw [fderiv_id]
    change LinearMap.det (LinearMap.id : V→ₗ[ℝ]V)=_
    simp [LinearMap.det_id]
  | succ k ih =>
    let E := layer lvl c f k
    let D := full lvl c f k
    have hE : DifferentiableAt ℝ E x :=
      (set_C lvl c hc (fun i a=>f i a) hf k).differentiable (by decide) x
    have hD : DifferentiableAt ℝ D (E x) := ((jets lvl c hc f hf hi k).1.differentiable (by decide)) (E x)
    change (fderiv ℝ (D ∘ E) x).det=_
    rw [fderiv_comp x hD hE]
    change LinearMap.det ((fderiv ℝ D (E x)).toLinearMap.comp (fderiv ℝ E x).toLinearMap)=_
    rw [LinearMap.det_comp]
    change (fderiv ℝ D (E x)).det*(fderiv ℝ E x).det=_
    rw [show (fderiv ℝ D (E x)).det=_ from ih (E x),
      show (fderiv ℝ E x).det=_ from VisitStackAuxiliaryLayerDeterminant.actual lvl c f k hc hf hi x,
      ←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rcases lt_trichotomy (lvl i) k with he|he|he
    · have ca : earlier lvl (lvl i) (E x)=earlier lvl (lvl i) x :=
        earlier_set lvl c (fun i a=>f i a) he.le x
      have rw₀ : (E x).2 i=x.2 i := by simp [E,layer,setLayer,he.ne]
      simp [he,he.ne,Nat.lt_succ_of_lt he,rowDet,ca,rw₀]
    · simp [he,rowDet]
    · simp [he.ne',he.not_gt,not_lt.mpr (Nat.succ_le_of_lt he)]

theorem inverse (lvl : I→ℕ) (c : I→V→Z) (f : I→Z→B≃B)
    (hc : ∀i,ContDiff ℝ 3 (c i))
    (hf : ∀i,ContDiff ℝ 3 (fun a : Z×B=>f i a.1 a.2))
    (hi : ∀i,ContDiff ℝ 3 (fun a : Z×B=>(f i a.1).symm a.2)) (k : ℕ) (x : V) :
    let E := full lvl c f k
    ((fderiv ℝ E.symm (E x)).det)*(∏i,if lvl i<k then rowDet lvl c f x i else 1)=1 := by
  intro E
  let D := fderiv ℝ E x
  let J := fderiv ℝ E.symm (E x)
  obtain ⟨hE,hI⟩ := jets lvl c hc f hf hi k
  have h := fderiv_comp x (show DifferentiableAt ℝ E.symm (E x) from hI.differentiable (by decide) _) 
    (show DifferentiableAt ℝ E x from hE.differentiable (by decide) _)
  have hId : (⇑E.symm ∘ ⇑E)=id := funext E.symm_apply_apply
  rw [hId,fderiv_id] at h
  change ContinuousLinearMap.id ℝ V=J.comp D at h
  have h' := congrArg (fun f : V→L[ℝ]V=>LinearMap.det f.toLinearMap) h.symm
  change LinearMap.det (J.toLinearMap.comp D.toLinearMap)=
    LinearMap.det (LinearMap.id : V→ₗ[ℝ]V) at h'
  rw [LinearMap.det_comp,LinearMap.det_id] at h'
  rw [←actual lvl c f hc hf hi k x]
  exact h'
end
end ColdStartV13.VisitStackAuxiliaryFullLayerDeterminant
#print axioms ColdStartV13.VisitStackAuxiliaryFullLayerDeterminant.actual
#print axioms ColdStartV13.VisitStackAuxiliaryFullLayerDeterminant.inverse
