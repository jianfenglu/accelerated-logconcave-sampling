import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.ClockSurvivalTablePrice
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A real path index used by the gain/time receiver is exactly the
scheduled extended table index. No replacement for the maximum or the
survival measure is made. In particular the initial t=0 row is covered
without cancelling a zero clock weight in ENNReal. -/
namespace ColdStartV13.V0808GainMaximumReadback
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.VisitLengthOmega (omega timeWeight timeWeight_measurable timeWeight_nonneg)
open scoped ENNReal
noncomputable section
variable {d : ℕ}

structure Path (C : Data d) where
  start : Icc (0:ℝ) (1/2)
  clock : C.ClockChoice
  red : Reduction C.p C.H
  row : C.Idx

instance (C : Data d) : Nonempty (Path C) :=
  ⟨⟨⟨0, by norm_num⟩,fun _ _=>⟨0,by norm_num⟩,fun _=>⟨0,by norm_num⟩,none⟩⟩

def t₀ (C : Data d) (r : Path C) : ℝ :=
  r.row.elim r.start.val (ClockScheduledTableAddresses.time C.p C.H)

def rowZ (C : Data d) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (r : Path C) : ℝ→ℝ≥0∞ :=
  C.Z r.start.property r.clock Λ r.red r.row

def Kpath (C : Data d) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (r : Path C) (s : ℝ) : ℝ :=
  (rowZ C Λ r s).toReal

def charge (C : Data d) (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (r : Path C) : ℝ≥0∞ :=
  ENNReal.ofReal ((t₀ C r)^2)*(∫⁻s,rowZ C Λ r s ∂survivalMeasure d step)

theorem flatten (C : Data d) (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ] :
    C.maximum step Λ = ⨆ r : Path C, charge C step Λ r := by
  apply le_antisymm
  · unfold Data.maximum Data.localMaximum
    refine iSup_le (fun t=>iSup_le (fun u=>iSup_le (fun ζ=>iSup_le (fun j=>?_))))
    exact le_iSup (charge C step Λ) ⟨t,u,ζ,j⟩
  · refine iSup_le (fun r=>?_ )
    unfold Data.maximum Data.localMaximum
    exact le_iSup_of_le r.start (le_iSup_of_le r.clock (le_iSup_of_le r.red
      (le_iSup_of_le r.row le_rfl)))

private theorem omega_read (step : ℕ) (F : ℝ→ℝ≥0∞) (hF : Measurable F)
    (hf : (∫⁻s,F s ∂survivalMeasure d step)≠⊤) :
    omega d step (fun s=>(F s).toReal)=(∫⁻s,F s ∂survivalMeasure d step).toReal := by
  let G := fun s=>ENNReal.ofReal (timeWeight d step s)
  have hm : Measurable G := (timeWeight_measurable d step).ennreal_ofReal
  have hi := integral_toReal hF.aemeasurable (ae_lt_top hF hf)
  refine Eq.trans ?_ hi
  unfold survivalMeasure omega
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  congr 1
  funext s
  rw [smul_eq_mul,ENNReal.toReal_ofReal (timeWeight_nonneg d step s)]

theorem row_read (C : Data d) (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (hFin : C.maximum step Λ≠⊤) (r : Path C) :
    (t₀ C r)^2*omega d step (Kpath C Λ r)=(charge C step Λ r).toReal := by
  by_cases hzero : t₀ C r=0
  · simp [charge,hzero]
  have hrow : charge C step Λ r≠⊤ := by
    apply ne_top_of_le_ne_top hFin
    rw [flatten C step Λ]
    exact le_iSup _ r
  have hs : ENNReal.ofReal ((t₀ C r)^2)≠0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hzero))
  have hI : (∫⁻s,rowZ C Λ r s ∂survivalMeasure d step)≠⊤ := by
    intro hInf
    apply hrow
    unfold charge
    rw [hInf,ENNReal.mul_top hs]
  have hm : Measurable (rowZ C Λ r) := C.measurable_Z r.start.property r.clock Λ r.red r.row
  unfold charge Kpath
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),omega_read step _ hm hI]

/-- The exact M and the range hypotheses of the original scalar
path consumer, derived from the one finite original table maximum. -/
theorem actual (C : Data d) (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (hFin : C.maximum step Λ≠⊤) :
    let a := fun r : Path C=>(t₀ C r)^2*omega d step (Kpath C Λ r)
    (∀r,0≤a r) ∧ BddAbove (range a) ∧ sSup (range a)=(C.maximum step Λ).toReal := by
  intro a
  have hEq (r : Path C) : a r=(charge C step Λ r).toReal := row_read C step Λ hFin r
  have hle (r : Path C) : charge C step Λ r≤C.maximum step Λ := by
    rw [flatten C step Λ]
    exact le_iSup _ r
  have hn (r : Path C) : charge C step Λ r≠⊤ := ne_top_of_le_ne_top hFin (hle r)
  refine ⟨fun r=>by rw [hEq]; exact ENNReal.toReal_nonneg,⟨(C.maximum step Λ).toReal,?_⟩,?_⟩
  · rintro _ ⟨r,rfl⟩
    rw [hEq]
    exact ENNReal.toReal_mono hFin (hle r)
  · rw [flatten C step Λ,ENNReal.toReal_iSup hn,sSup_range]
    exact congrArg iSup (funext hEq)

end
end ColdStartV13.V0808GainMaximumReadback

#assert_standard_axioms ColdStartV13.V0808GainMaximumReadback.actual
#print axioms ColdStartV13.V0808GainMaximumReadback.actual
