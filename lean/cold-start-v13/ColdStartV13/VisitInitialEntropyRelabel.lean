import ColdStartV13.VisitImpulseCompactObservedRaw

namespace ColdStartV13.VisitInitialEntropyRelabel
open MeasureTheory ProbabilityTheory Set Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitImpulseCompactObservedRaw ColdStartV13.VisitImpulseTreeRestriction
open ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRetainedArrayBayes
open scoped ENNReal
noncomputable section

variable {d k m n : ℕ}
local notation "X" => Space d

def relabel (e : n=m) : Fin n ↪ Fin m where
  toFun i := i.cast e
  inj' := fun _i _j h=>Fin.ext (congrArg (fun a : Fin m=>a.val) h)

theorem cast_measurable (e : n=m) : Measurable (castArray (d:=d) e) := by
  subst m
  exact measurable_id

theorem keep_cast (e : n=m) (I : Fin k ↪ Fin n) (y : ArraySpace m d) :
    keep (I.trans (relabel e)) y=keep I (castArray e.symm y) := by
  subst m
  ext i
  simp only [keep_apply]
  rfl

theorem test_cast (e : n=m) (I : Fin k ↪ Fin n) (μ : Measure (ArraySpace m d))
    (T : ArraySpace k d→ℝ≥0∞) (hT : Measurable T) :
    (∫⁻ y,T (keep (I.trans (relabel e)) y) ∂μ)=
      ∫⁻ y,T (keep I y) ∂μ.map (castArray e.symm) := by
  have hF : Measurable (fun y : ArraySpace n d=>T (keep I y)) :=
    hT.comp (keep I).continuous.measurable
  rw [lintegral_map (μ:=μ) (f:=fun y : ArraySpace n d=>T (keep I y))
    (g:=castArray e.symm) hF (cast_measurable e.symm)]
  apply lintegral_congr
  intro y
  rw [keep_cast]

theorem cast_coeff {p H H' : ℕ} (eH : H=H') (β s : ℝ) :
    let e := congrArg (fun H=>Total p H+1) eH
    (fun i : Fin (Total p H'+1)=>full β (retained p H (fun _=>⟨1,by simp⟩) s) (i.cast e.symm))=
      full β (retained p H' (fun _=>⟨1,by simp⟩) s) := by
  subst H'
  rfl

theorem cast_law {p H H' : ℕ} (eH : H=H') (μ : Measure X) (β s : ℝ) :
    let e := congrArg (fun H=>Total p H+1) eH
    let Q := axis (d:=d) β (full β (retained p H (fun _=>⟨1,by simp⟩) s))
    let Q' := axis (d:=d) β (full β (retained p H' (fun _=>⟨1,by simp⟩) s))
    ((sourceRetainedJoint μ Q β).fst).map (castArray e)=(sourceRetainedJoint μ Q' β).fst := by
  subst H'
  change ((sourceRetainedJoint μ _ β).fst).map id=(sourceRetainedJoint μ _ β).fst
  rw [Measure.map_id]

theorem support_cast {p h H : ℕ} (eH : h+1=H) (β s : ℝ)
    (i : Fin (Total p H+1))
    (hi : i∉Finset.univ.map ((select (p:=p) (h:=h)).trans
      (relabel (congrArg (fun H=>Total p H+1) eH)))) :
    full β (retained p H (fun _=>⟨1,by simp⟩) s) i=0 := by
  subst H
  apply coeff_support (p:=p) (h:=h) _ s β i
  intro hm
  rcases Finset.mem_map.mp hm with ⟨j,hj,he⟩
  apply hi
  exact Finset.mem_map.mpr ⟨j,hj,he⟩

theorem root_cast {p h H : ℕ} (eH : h+1=H) :
    ((select (p:=p) (h:=h)).trans (relabel (congrArg (fun H=>Total p H+1) eH)))
      (slot (p:=p) (h:=h) none)=(0:Fin (Total p H)).castSucc := by
  subst H
  apply Fin.ext
  change ((select (p:=p) (h:=h)) (slot (p:=p) (h:=h) none)).val=0
  exact congrArg Fin.val (select_root (p:=p) (h:=h))

#print axioms test_cast
#print axioms cast_coeff
#print axioms cast_law
#print axioms support_cast
#print axioms root_cast
end
end ColdStartV13.VisitInitialEntropyRelabel
