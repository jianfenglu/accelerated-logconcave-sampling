import ColdStartV13.VisitStackAuxiliaryTreeRestriction
import ColdStartV13.VisitStackAuxiliaryRetainKeep
import ColdStartV13.VisitReducedPaddedRows
import ColdStartV13.VisitActualMixedGainTape


namespace ColdStartV13.VisitStackAuxiliaryColumnIdentity
open Set Finset Real
open ColdStartV13.VisitStackAuxiliaryFullLabels ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitStackAuxiliaryTreeRestriction ColdStartV13.VisitStackAuxiliaryRetainKeep
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitArrayConditioning
noncomputable section
local notation "Tn" => ClockScheduledRetainedColumn.size
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

variable {p h : ℕ}

def bodyEmb : Fin (physicalCount p h+Wn p h) ↪ Fin (Total p (h+1)) :=
  ⟨body,body_injective⟩

def physicalCoeffs (ζ : Reduction p (h+1)) (s : ℝ) :
    Fin (physicalCount p h+Wn p h)→ℝ :=
  retained p (h+1) ζ s ∘ body

theorem body_support (ζ : Reduction p (h+1)) (s : ℝ) (j : Fin (Total p (h+1)))
    (hj : j∉Finset.univ.map (bodyEmb (p:=p) (h:=h))) :
    retained p (h+1) ζ s j=0 := by
  have hmiss : j.castSucc∉Finset.univ.map (select (p:=p) (h:=h)) := by
    intro hm
    rcases Finset.mem_map.mp hm with ⟨k,_,hk⟩
    induction k using Fin.lastCases with
    | last =>
        rw [select_spare] at hk
        exact Fin.castSucc_ne_last _ hk.symm
    | cast k =>
        apply hj
        refine Finset.mem_map.mpr ⟨k,Finset.mem_univ _,?_⟩
        rw [select_cast] at hk
        exact Fin.castSucc_injective _ hk
  simpa only [full,Fin.lastCases_castSucc] using coeff_support ζ s 1 j.castSucc hmiss

theorem physical_mass (ζ : Reduction p (h+1)) (s : ℝ) :
    mass (physicalCoeffs ζ s)=mass (retained p (h+1) ζ s) := by
  unfold mass physicalCoeffs
  exact square_mass (bodyEmb (p:=p) (h:=h)) (retained p (h+1) ζ s) (body_support ζ s)

theorem same_column (ζ : Reduction p (h+1)) (s β : ℝ) :
    full β (retained p (h+1) ζ s) ∘ select =
      full β (physicalCoeffs ζ s) := by
  funext j
  induction j using Fin.lastCases with
  | last => simp only [Function.comp_apply,select_spare,full,Fin.lastCases_last,physical_mass]
  | cast j =>
      simp only [Function.comp_apply,select_cast,full,Fin.lastCases_castSucc,physicalCoeffs]

/-- Exact finite momentum coefficient, including the distinguished
spare; no recompletion after dropping a nonzero physical coefficient. -/
theorem observed_full {n : ℕ} (η : Fin n→ℝ) (hη : mass η<1) {β : ℝ} (hb : 0<β) :
    (fun j=>β*observedColumn (spareCompletion η) (Fin.last n) β j)=full β η := by
  have hs : 0<Real.sqrt (1-mass η) := Real.sqrt_pos.mpr (sub_pos.mpr hη)
  funext j
  induction j using Fin.lastCases with
  | last =>
      simp only [observedColumn,full,Fin.lastCases_last,scaledSpare,ite_true,spareGain,
        spareCompletion,Fin.snoc_last]
      change β*((Real.sqrt (β^2-(1-(Real.sqrt (1-mass η))^2))/Real.sqrt (1-mass η))*
        Real.sqrt (1-mass η)/β)=Real.sqrt (β^2-mass η)
      rw [Real.sq_sqrt (sub_nonneg.mpr hη.le),sub_sub_cancel,
        div_mul_cancel₀ _ hs.ne',←mul_div_assoc,mul_div_cancel_left₀ _ hb.ne']
  | cast j =>
      simp only [observedColumn,full,Fin.lastCases_castSucc,scaledSpare,Fin.castSucc_ne_last,
        ite_false,spareCompletion,Fin.snoc_castSucc]
      rw [←mul_div_assoc,mul_div_cancel_left₀ _ hb.ne']

end
end ColdStartV13.VisitStackAuxiliaryColumnIdentity
#print axioms ColdStartV13.VisitStackAuxiliaryColumnIdentity.body_support
#print axioms ColdStartV13.VisitStackAuxiliaryColumnIdentity.same_column
#print axioms ColdStartV13.VisitStackAuxiliaryColumnIdentity.observed_full
