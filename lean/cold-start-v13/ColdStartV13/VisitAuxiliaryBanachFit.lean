import ColdStartV13.VisitAuxiliaryFitRMS
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! The same exact source gain fit in the Banach space L² of Gaussian
inputs. This is the manuscript's L²-valued time slice; no uniform-in-time
pathwise bound, or moment of such a bound, is imposed. -/
namespace ColdStartV13.VisitAuxiliaryBanachFit

open MeasureTheory Set Filter
open ColdStartV13.VisitRMS ColdStartV13.VisitCoupledRMS ColdStartV13.VisitAuxiliaryFitRMS
open ColdStartV13.VisitClockFit ColdStartV13.VisitClockCancellation
open ColdStartV13.VisitCoupledDiscrepancy ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitCoefficients
open ColdStartV13.Quadrature ColdStartV13.QuadratureTail ColdStartV13.QuadratureTensor
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p d k : ℕ} {q L : ℝ}

local instance atLeastOneTwo : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩

abbrev Field (μ : Measure Ω) (d : ℕ) := Lp (Space d) 2 μ

structure LpSlice (μ : Measure Ω) (D : Auxiliary (Ω:=Ω) p d q L k) (s : ℕ) where
  Gstar : ℝ → Field μ d
  Qzero : Field μ d
  table : Cube p → Field μ d
  f : ℝ → Field μ d
  B : ℝ
  Dout : ℝ
  Bpos : 0 ≤ B
  startGain : ⇑(Gstar 0) =ᵐ[μ] fun z => WithLp.toLp 2 (readGain (D.noise z) (D.cfg z))
  endGain : ⇑(Gstar 1) =ᵐ[μ] fun z => WithLp.toLp 2 (D.exactGain z)
  zeroForce : ⇑Qzero =ᵐ[μ] fun z => WithLp.toLp 2 (D.Q z)
  startRow : ∀ i : Clock p, table (startIndex i) = Qzero
  outputRow : ∀ i : Clock p, ⇑(table (outIndex i)) =ᵐ[μ] fun z => WithLp.toLp 2 (D.childForce z i)
  certificate : SliceCertificate s f B
  deriv : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt Gstar (D.δ • (Qzero-f u)) u
  outputError : ∀ i : Clock p, ‖table (outIndex i)-f (node ((2^p)^2) i)‖ ≤ Dout

theorem lp_mean_evaluation {I : Type*} [Fintype I] (μ : Measure Ω)
    (w : I→ℝ) (f : I→Field μ d) (g : I→Ω→Space d)
    (h : ∀ i, ⇑(f i) =ᵐ[μ] g i) :
    ⇑(ForceTree.mean w f) =ᵐ[μ] fun z => ∑ i, w i • g i z := by
  unfold ForceTree.mean
  refine (Lp.coeFn_finsetSum Finset.univ (fun i => w i • f i)).trans ?_
  have hi (i : I) : ⇑(w i • f i) =ᵐ[μ] fun z => w i • g i z :=
    (Lp.coeFn_smul (w i) (f i)).trans ((h i).mono fun z hz => congrArg (fun x => w i • x) hz)
  have hall : ∀ᵐ z ∂μ, ∀ i, (w i • f i : Field μ d) z = w i • g i z :=
    Filter.eventually_all.mpr hi
  filter_upwards [hall] with z hz
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => hz i)

def lpClockDefect {μ : Measure Ω} {D : Auxiliary (Ω:=Ω) p d q L k} {s : ℕ}
    (F : LpSlice μ D s) : Field μ d :=
  F.Gstar 0+D.δ • (F.Qzero-ForceTree.mean (outputWeight p) (fun i => F.table (outIndex i)))-
    F.Gstar 1

theorem lp_clock_eval {μ : Measure Ω} {D : Auxiliary (Ω:=Ω) p d q L k} {s : ℕ}
    (F : LpSlice μ D s) : ⇑(lpClockDefect F) =ᵐ[μ] clockDefect D := by
  let G : Ω→Space d := fun z => WithLp.toLp 2 (readGain (D.noise z) (D.cfg z))
  let Q : Ω→Space d := fun z => WithLp.toLp 2 (D.Q z)
  let C : Clock p→Ω→Space d := fun i z => WithLp.toLp 2 (D.childForce z i)
  let T := ForceTree.mean (outputWeight p) (fun i => F.table (outIndex i))
  have hT : ⇑T =ᵐ[μ] fun z => ∑ i, outputWeight p i • C i z :=
    lp_mean_evaluation μ _ _ C F.outputRow
  have hQT : ⇑(F.Qzero-T) =ᵐ[μ] fun z => Q z-∑ i, outputWeight p i • C i z :=
    (Lp.coeFn_sub _ _).trans (F.zeroForce.sub hT)
  have hδ : ⇑(D.δ • (F.Qzero-T)) =ᵐ[μ] fun z => D.δ • (Q z-∑ i, outputWeight p i • C i z) :=
    (Lp.coeFn_smul D.δ _).trans (hQT.mono fun _ he => congrArg (fun x => D.δ • x) he)
  have hPlus : ⇑(F.Gstar 0+D.δ • (F.Qzero-T)) =ᵐ[μ]
      fun z => G z+D.δ • (Q z-∑ i, outputWeight p i • C i z) :=
    (Lp.coeFn_add _ _).trans (F.startGain.add hδ)
  refine (Lp.coeFn_sub _ _).trans ((hPlus.sub F.endGain).mono ?_)
  intro z he
  rw [he]
  simp only [clockDefect,approxClock,ForceTree.mean,Pi.sub_apply,G,Q,C,
    WithLp.toLp_sub,WithLp.toLp_add,WithLp.toLp_smul,WithLp.toLp_sum]

theorem source_clock_rms_banach_fit {μ : Measure Ω}
    {D : Auxiliary (Ω:=Ω) p d q L k} {M s : ℕ} (F : LpSlice μ D s)
    (hp : 1≤p) (hM : M≤(2^p)^2+1) (hFreq : 2*(s+4)≤M) (hδ : 0<D.δ) :
    MemLp (clockDefect D) 2 μ ∧
      rms μ (clockDefect D) ≤ D.δ*(F.Dout+fitCoeff p M s*F.B) := by
  have hc := clock_fit_of_exact_gain hp hM hFreq F.Gstar F.Qzero D.δ F.table
    F.startRow F.Bpos F.certificate F.deriv F.outputError
  rw [fitted_clock_endpoint hp D.δ (F.Gstar 0) F.Qzero F.table F.startRow,abs_of_pos hδ] at hc
  have hp' : MemLp (clockDefect D) 2 μ :=
    (memLp_congr_ae (lp_clock_eval F)).mp (Lp.memLp (lpClockDefect F))
  refine ⟨hp',?_⟩
  rw [rms,← eLpNorm_congr_ae (lp_clock_eval F),← Lp.norm_def]
  refine hc.trans_eq (congrArg (fun u => D.δ*(F.Dout+u)) ?_)
  unfold fitCoeff baseError
  ring

theorem source_return_rms_banach_fit {μ : Measure Ω}
    {D : Auxiliary (Ω:=Ω) p d q L k} {M s : ℕ} (F : LpSlice μ D s)
    (hp : 1≤p) (hM : M≤(2^p)^2+1) (hFreq : 2*(s+4)≤M) (hδ : 0<D.δ) (ε : ℝ)
    (hChild : ∀ i, MemLp (childError D i) 2 μ)
    (hBudget : F.Dout+fitCoeff p M s*F.B ≤ ε^8) :
    MemLp (returnError D) 2 μ ∧
      rms μ (returnError D) ≤ (∑ i : Clock p, outputWeight p i*rms μ (childError D i))+ε^8 := by
  obtain ⟨hm,h⟩ := source_clock_rms_banach_fit F hp hM hFreq hδ
  exact source_return_scheduled μ D hδ ε hChild hm (h.trans (mul_le_mul_of_nonneg_left hBudget hδ.le))

end
end ColdStartV13.VisitAuxiliaryBanachFit
