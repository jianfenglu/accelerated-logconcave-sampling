import ColdStartV13.VisitRMS
import ColdStartV13.VisitCoupledDiscrepancy
import ColdStartV13.VisitArrayConditioning

/-! Lift the exact auxiliary controller's return identity to the paper's
Euclidean RMS treatment. The native stored coordinates carry a Pi norm;
conversion to Euclidean space occurs before taking L², with no dimension
conversion loss. -/
namespace ColdStartV13.VisitCoupledRMS

open MeasureTheory
open ColdStartV13.VisitRMS ColdStartV13.VisitCoupledDiscrepancy
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitCoefficients ColdStartV13.Quadrature ColdStartV13.QuadratureTensor
open scoped ENNReal

noncomputable section

structure Auxiliary {Ω : Type*} (p d : ℕ) (q L : ℝ) (k : ℕ) where
  cfg : Ω → Config p d
  noise : Ω → Noise p d
  grad : Vec d → Vec d
  δ : ℝ
  speed : ∀ z, (cfg z).row.speed = δ
  auxiliary : ∀ z, (cfg z).task = .auxiliary
  exactGain : Ω → Vec d
  Q : Ω → Vec d
  compareChild : Ω → Clock p → Vec d
  childForce : Ω → Clock p → Vec d

variable {Ω : Type*} {p d k : ℕ} {q L : ℝ}

def clockDefect (D : Auxiliary (Ω:=Ω) p d q L k) (z : Ω) : Space d :=
  WithLp.toLp 2 (approxClock (outputWeight p) D.δ
    (readGain (D.noise z) (D.cfg z)) (D.Q z) (D.childForce z)-D.exactGain z)

def childError (D : Auxiliary (Ω:=Ω) p d q L k) (i : Clock p) (z : Ω) : Space d :=
  WithLp.toLp 2 (outputReturns q L D.grad (D.noise z) k (D.cfg z) i-D.compareChild z i)

def returnError (D : Auxiliary (Ω:=Ω) p d q L k) (z : Ω) : Space d :=
  WithLp.toLp 2 ((visit q L D.grad (D.noise z) (k+1) (D.cfg z)).value-
    idealAuxReturn (outputWeight p) D.δ (D.exactGain z) (D.Q z)
      (D.compareChild z) (D.childForce z))

theorem return_error_exact (D : Auxiliary (Ω:=Ω) p d q L k) (hδ : D.δ≠0) (z : Ω) :
    returnError D z = (∑ i : Clock p, outputWeight p i • childError D i z) -
      D.δ⁻¹ • clockDefect D z := by
  have hs := D.speed z
  have hδ' : (D.cfg z).row.speed≠0 := hs.symm ▸ hδ
  have he := actual_aux_discrepancy q L D.grad (D.noise z) k (D.cfg z)
    (D.auxiliary z) hδ' (D.exactGain z) (D.Q z) (D.compareChild z) (D.childForce z)
  dsimp only at he
  rw [hs] at he
  unfold returnError
  rw [he]
  simp only [ForceTree.mean,WithLp.toLp_sub,WithLp.toLp_smul,WithLp.toLp_sum,
    childError,clockDefect]

section Probability
variable [MeasurableSpace Ω]

theorem source_return_rms (μ : Measure Ω) (D : Auxiliary (Ω:=Ω) p d q L k)
    (hδ : 0<D.δ)
    (hChild : ∀ i, MemLp (childError D i) 2 μ) (hClock : MemLp (clockDefect D) 2 μ) :
    MemLp (returnError D) 2 μ ∧
    rms μ (returnError D) ≤ (∑ i : Clock p, outputWeight p i*rms μ (childError D i))+
      D.δ⁻¹*rms μ (clockDefect D) := by
  have hEq : returnError D =
      (fun z => ∑ i, outputWeight p i • childError D i z) -
        D.δ⁻¹ • clockDefect D := funext (return_error_exact D hδ.ne')
  rw [hEq]
  obtain ⟨hm,hbound⟩ := rms_weighted_sum_le μ (outputWeight p) (childError D) hChild
  have hmC := hClock.const_smul D.δ⁻¹
  refine ⟨hm.sub hmC, (rms_sub_le μ hm hmC).trans ?_⟩
  rw [rms_smul,abs_of_nonneg (inv_nonneg.mpr hδ.le)]
  refine add_le_add (hbound.trans_eq ?_) le_rfl
  apply Finset.sum_congr rfl
  intro i _
  rw [abs_of_nonneg (show 0 ≤ outputWeight p i from (clenshawCurtis_bounds _ _).1.le)]

theorem source_return_scheduled (μ : Measure Ω) (D : Auxiliary (Ω:=Ω) p d q L k)
    (hδ : 0<D.δ) (e : ℝ)
    (hChild : ∀ i, MemLp (childError D i) 2 μ) (hClock : MemLp (clockDefect D) 2 μ)
    (he : rms μ (clockDefect D) ≤ D.δ*e^8) :
    MemLp (returnError D) 2 μ ∧
    rms μ (returnError D) ≤ (∑ i : Clock p, outputWeight p i*rms μ (childError D i))+e^8 := by
  obtain ⟨hm,h⟩ := source_return_rms μ D hδ hChild hClock
  refine ⟨hm,h.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hδ.le)).trans_eq ?_))⟩
  rw [←mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul]

/-- Closing the raw local-return recurrence from the proved fixed-state
clock residual and the actual coupled history / fresh-noise law. The
fresh fit is still a separately stated analytic input. -/
theorem source_return_from_fixed_state_fit (μ : Measure Ω)
    (D : Auxiliary (Ω:=Ω) p d q L k) (hδ : 0<D.δ) (e : ℝ)
    (hChild : ∀ i, MemLp (childError D i) 2 μ)
    {H T : Type*} [MeasurableSpace H] [MeasurableSpace T]
    {past : Measure H} [IsProbabilityMeasure past] {fresh : Measure T} [SFinite fresh]
    {pick : Ω → H×T} (hLaw : MeasurePreserving pick μ (past.prod fresh))
    {defect : H×T → Space d} (hDef : Measurable defect)
    (hExact : clockDefect D = defect ∘ pick)
    (hMem : ∀ h, MemLp (fun z => defect (h,z)) 2 fresh)
    (hFit : ∀ h, rms fresh (fun z => defect (h,z)) ≤ D.δ*e^8) :
    MemLp (returnError D) 2 μ ∧
    rms μ (returnError D) ≤ (∑ i : Clock p, outputWeight p i*rms μ (childError D i))+e^8 := by
  have he : 0 ≤ D.δ*e^8 := mul_nonneg hδ.le (by positivity)
  obtain ⟨hm,hb⟩ := rms_lift_joint_product hLaw defect hDef he hMem hFit
  rw [← hExact] at hm hb
  exact source_return_scheduled μ D hδ e hChild hm hb

end Probability
end
end ColdStartV13.VisitCoupledRMS
