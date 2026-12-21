import ColdStartV13.VisitCreatorAncestry
import ColdStartV13.VisitRetainedAbsoluteMass
import ColdStartV13.VisitReferenceBirthWeight
import ColdStartV13.VisitCanonicalTreeEnvelope

/-! On the exact source ancestry, only creating a row can increase its
corrected-center error. This module gives its precise scheduled per-
creation increment using only the genuine reference-return RMS. -/
namespace ColdStartV13.VisitCreatorScheduledStep

open MeasureTheory
open ColdStartV13.VisitCanonicalAuxiliary ColdStartV13.VisitSourceCreator
open ColdStartV13.VisitCreatorAncestry ColdStartV13.VisitCreatorRMS
open ColdStartV13.VisitReferenceBirthWeight ColdStartV13.VisitRetainedAbsoluteMass
open ColdStartV13.VisitCanonicalTreeEnvelope
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitShift ColdStartV13.VisitScales ColdStartV13.VisitAuxiliaryContraction
open ColdStartV13.VisitRecursiveGaussian ColdStartV13.VisitDistinctReferences
open ColdStartV13.VisitErrorWeights ColdStartV13.VisitRMS ColdStartV13.VisitArrayConditioning
open scoped BigOperators ENNReal

noncomputable section

variable {A K s d n k : ℕ} {cfg : Config (s*A) d}
variable {Ω : Type*} [MeasurableSpace Ω]

/-- An inactive coefficient costs exactly zero even if one never
evaluates or analyzes an actual query at that address. -/
def activeRefError {p : ℕ} {q L : ℝ} (D : Creator (Ω:=Ω) p d q L k)
    (j : Fin D.refs.length) : Ω→Space d :=
  if (D.refs.get j).2=0 then 0 else referenceError D j

/-- Pointwise-to-RMS creator step with no integrability required for
inactive/ghost references. -/
private theorem active_creator_rms {p : ℕ} {q L : ℝ} (μ : Measure Ω)
    (D : Creator (Ω:=Ω) p d q L k) (i : Cube p)
    (hr : D.radius≠0) (hw : endpoint (R q (D.radius*D.speed))≠0)
    (hParent : MemLp (parentDelta D) 2 μ)
    (hRefs : ∀ j, (D.refs.get j).2≠0 → MemLp (referenceError D j) 2 μ) :
    MemLp (childDelta D i) 2 μ ∧
      rms μ (childDelta D i)≤rms μ (parentDelta D)+
        ∑ j, |(D.refs.get j).2| * rms μ (activeRefError D j) := by
  have hActive (j) : MemLp (activeRefError D j) 2 μ := by
    by_cases h : (D.refs.get j).2=0
    · simpa only [activeRefError,ite_eq_left h] using (MemLp.zero : MemLp (0:Ω→Space d) 2 μ)
    · simpa only [activeRefError,ite_eq_right h] using hRefs j h
  have hEq : childDelta D i=parentDelta D+
    creatorFraction D i • (fun ω => ∑ j, (D.refs.get j).2 • activeRefError D j ω) := by
    funext ω
    rw [child_delta_eq D i ω hr hw]
    simp only [Pi.add_apply,Pi.smul_apply]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : (D.refs.get j).2=0
    · rw [h,zero_smul,zero_smul]
    · have he : activeRefError D j = referenceError D j := ite_eq_right h
      rw [he]
  obtain ⟨hMem,hb⟩ := rms_weighted_sum_le μ (fun j => (D.refs.get j).2) (activeRefError D) hActive
  have hm := hMem.const_smul (creatorFraction D i)
  rw [hEq]
  refine ⟨hParent.add hm,(rms_add_le μ hParent hm).trans (add_le_add le_rfl ?_)⟩
  rw [rms_smul]
  exact (mul_le_of_le_one_left (rms_nonneg _ _) (creator_fraction_le_one D i hw)).trans hb

/-- Scheduled correction increment on the literal paired auxiliary
creator. Its assumptions name only current and nonzero reference call
errors; every scale/cardinality loss is proved by the real row. -/
theorem actual_created_rms (μ : Measure Ω) (P : Parameters A K s d)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (grad : Vec d→Vec d) (states : Ω→State cfg)
    {E : ℝ} (hE : 0≤E) (i : Cube (s*A)) :
    let q := Precision.q A K
    let D := instantiateCreator P k live hDepth grad states
    let b := weight q (k+1) cfg
    MemLp (fun ω => currentError P (states ω)) 2 μ →
    (∀ j : Fin cfg.row.refs.length, (cfg.row.refs.get j).2≠0 →
      MemLp (referenceError D j) 2 μ ∧
        rms μ (referenceError D j)≤weight q k (refTarget (liveDistinct live).1 j)*E) →
    MemLp (childDelta D i) 2 μ ∧
      rms μ (childDelta D i)≤rms μ (fun ω => currentError P (states ω))+(q^50)⁻¹*b*E := by
  intro q D b hCurrent hRefs
  obtain ⟨hr,_,_,_,hR,_,hR1,_⟩ := live_geometry live P.large P.grid P.dyadic P.cutoff
  have hω : endpoint (R q (D.radius*D.speed))≠0 := (Real.sqrt_pos.mpr (by
    change 0<1-(R q (cfg.row.radius*cfg.row.speed))^2
    change 0<R q (cfg.row.radius*cfg.row.speed) at hR
    change R q (cfg.row.radius*cfg.row.speed)≤1/2 at hR1
    nlinarith)).ne'
  have hParent : parentDelta D=fun ω => currentError P (states ω) := by
    funext ω
    simp only [parentDelta,instantiateCreator,currentError,WithLp.toLp_sub,WithLp.toLp_ofLp,D]
  have hC : MemLp (parentDelta D) 2 μ := hParent ▸ hCurrent
  obtain ⟨hMem,hRMS⟩ := active_creator_rms μ D i hr.ne' hω hC (fun j h => (hRefs j h).1)
  rw [hParent] at hRMS
  refine ⟨hMem,hRMS.trans (add_le_add le_rfl ?_)⟩
  have hq : 0<q := Precision.q_pos (by have h := P.grid; omega)
  have hCoef := live_retained_absolute_sum P.large P.grid P.dyadic P.cutoff live
    (by omega : n<K/2)
  have hShift := live_weighted_shift_sum P.large P.grid P.dyadic P.cutoff live
    (show 1≤k+1 by omega) (show 0≤(q^18)⁻¹ by positivity) hE
    (fun j => rms μ (activeRefError D j)) hCoef (fun j hj => by
      have h := (hRefs j hj).2
      have he : activeRefError D j = referenceError D j := ite_eq_right hj
      change rms μ (activeRefError D j)≤_
      rwa [he])
  change (∑ j : Fin cfg.row.refs.length,
    |(cfg.row.refs.get j).2| * rms μ (activeRefError D j))≤_
  refine hShift.trans_eq ?_
  change (((q^18)⁻¹*(q^32)⁻¹)*b*E)=(q^50)⁻¹*b*E
  rw [← mul_inv,← pow_add]

end
end ColdStartV13.VisitCreatorScheduledStep

#print axioms ColdStartV13.VisitCreatorScheduledStep.actual_created_rms
