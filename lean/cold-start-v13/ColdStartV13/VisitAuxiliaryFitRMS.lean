import ColdStartV13.VisitCoupledRMS
import ColdStartV13.VisitClockFit

/-! Conditional point-query errors from the exact first time-slice
certificate. The slice and clock are in the manuscript's Euclidean
norm, even though the executed table is stored in raw coordinates. -/
namespace ColdStartV13.VisitAuxiliaryFitRMS

open MeasureTheory Set
open ColdStartV13.VisitRMS ColdStartV13.VisitCoupledRMS
open ColdStartV13.VisitClockFit ColdStartV13.VisitClockCancellation
open ColdStartV13.VisitCoupledDiscrepancy ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitCoefficients
open ColdStartV13.Quadrature ColdStartV13.QuadratureTail ColdStartV13.QuadratureTensor
open scoped ENNReal

noncomputable section

variable {Ω : Type*} {p d k : ℕ} {q L : ℝ}

structure TimeSlice (D : Auxiliary (Ω:=Ω) p d q L k) (s : ℕ) where
  Gstar : Ω → ℝ → Space d
  table : Ω → Cube p → Space d
  f : Ω → ℝ → Space d
  B : Ω → ℝ
  Dout : Ω → ℝ
  Bpos : ∀ z, 0 ≤ B z
  startGain : ∀ z, Gstar z 0 = WithLp.toLp 2 (readGain (D.noise z) (D.cfg z))
  endGain : ∀ z, Gstar z 1 = WithLp.toLp 2 (D.exactGain z)
  startRow : ∀ z (i : Clock p), table z (startIndex i) = WithLp.toLp 2 (D.Q z)
  outputRow : ∀ z (i : Clock p), table z (outIndex i) = WithLp.toLp 2 (D.childForce z i)
  certificate : ∀ z, SliceCertificate s (f z) (B z)
  deriv : ∀ z u, u ∈ Icc (0:ℝ) 1 →
    HasDerivAt (Gstar z) (D.δ • (WithLp.toLp 2 (D.Q z)-f z u)) u
  outputError : ∀ z (i : Clock p), ‖table z (outIndex i)-f z (node ((2^p)^2) i)‖ ≤ Dout z

def fitCoeff (p M s : ℕ) : ℝ := (1+valueNorm ((2^p)^2))*baseError M s 1

theorem fitCoeff_nonneg (p M s : ℕ) : 0 ≤ fitCoeff p M s := by
  unfold fitCoeff valueNorm baseError
  positivity

theorem pointwise_euclidean_fit {D : Auxiliary (Ω:=Ω) p d q L k} {M s : ℕ}
    (F : TimeSlice D s) (hp : 1≤p) (hM : M≤(2^p)^2+1) (hFreq : 2*(s+4)≤M)
    (z : Ω) :
    ‖clockDefect D z‖ ≤ |D.δ| * (F.Dout z+fitCoeff p M s*F.B z) := by
  let Q := WithLp.toLp 2 (D.Q z)
  have hc := clock_fit_of_exact_gain hp hM hFreq (F.Gstar z) Q D.δ (F.table z)
    (F.startRow z) (F.Bpos z) (F.certificate z) (F.deriv z) (F.outputError z)
  rw [fitted_clock_endpoint hp D.δ (F.Gstar z 0) Q (F.table z) (F.startRow z)] at hc
  simp only [show Q=WithLp.toLp 2 (D.Q z) from rfl,F.startGain,F.endGain,ForceTree.mean,F.outputRow] at hc
  have he : clockDefect D z =
      WithLp.toLp 2 (readGain (D.noise z) (D.cfg z))+
        D.δ • (WithLp.toLp 2 (D.Q z)-∑ i : Clock p, outputWeight p i •
          WithLp.toLp 2 (D.childForce z i))-WithLp.toLp 2 (D.exactGain z) := by
    simp only [clockDefect,approxClock,ForceTree.mean,
      WithLp.toLp_sub,WithLp.toLp_add,WithLp.toLp_smul,WithLp.toLp_sum]
  rw [he]
  refine hc.trans_eq (congrArg (fun u => |D.δ| * (F.Dout z+u)) ?_)
  unfold fitCoeff baseError
  ring

section Probability
variable [MeasurableSpace Ω]

theorem source_clock_rms_of_time_slice
    (μ : Measure Ω) {D : Auxiliary (Ω:=Ω) p d q L k} {M s : ℕ} (F : TimeSlice D s)
    (hp : 1≤p) (hM : M≤(2^p)^2+1) (hFreq : 2*(s+4)≤M) (hδ : 0<D.δ)
    (hDef : AEStronglyMeasurable (clockDefect D) μ)
    (hDout : MemLp F.Dout 2 μ) (hB : MemLp F.B 2 μ) :
    MemLp (clockDefect D) 2 μ ∧
      rms μ (clockDefect D) ≤ D.δ*(rms μ F.Dout+fitCoeff p M s*rms μ F.B) := by
  let c := fitCoeff p M s
  let H := D.δ • (F.Dout+c • F.B)
  have hH : MemLp H 2 μ := (hDout.add (hB.const_smul c)).const_smul D.δ
  have hb : ∀ᵐ z ∂μ, ‖clockDefect D z‖≤H z := Filter.Eventually.of_forall fun z => by
    simpa only [H,c,Pi.smul_apply,Pi.add_apply,smul_eq_mul,abs_of_pos hδ]
      using pointwise_euclidean_fit F hp hM hFreq z
  obtain ⟨hm,hR⟩ := rms_le_of_real_dominator μ hDef hH hb
  refine ⟨hm,hR.trans ?_⟩
  have hh := rms_add_le μ hDout (hB.const_smul c)
  rw [rms_smul,abs_of_nonneg (fitCoeff_nonneg p M s)] at hh
  unfold H
  rw [rms_smul,abs_of_pos hδ]
  exact mul_le_mul_of_nonneg_left hh hδ.le

/-- Actual point-query return at the explicit precision budget of the
weighted maximum in the manuscript. -/
theorem source_return_rms_of_time_slice
    (μ : Measure Ω) {D : Auxiliary (Ω:=Ω) p d q L k} {M s : ℕ} (F : TimeSlice D s)
    (hp : 1≤p) (hM : M≤(2^p)^2+1) (hFreq : 2*(s+4)≤M) (hδ : 0<D.δ) (ε : ℝ)
    (hDef : AEStronglyMeasurable (clockDefect D) μ)
    (hChild : ∀ i, MemLp (childError D i) 2 μ)
    (hDout : MemLp F.Dout 2 μ) (hB : MemLp F.B 2 μ)
    (hBudget : rms μ F.Dout+fitCoeff p M s*rms μ F.B ≤ ε^8) :
    MemLp (returnError D) 2 μ ∧
      rms μ (returnError D) ≤ (∑ i : Clock p, outputWeight p i*rms μ (childError D i))+ε^8 := by
  obtain ⟨hm,h⟩ := source_clock_rms_of_time_slice μ F hp hM hFreq hδ hDef hDout hB
  exact source_return_scheduled μ D hδ ε hChild hm (h.trans (mul_le_mul_of_nonneg_left hBudget hδ.le))

end Probability
end
end ColdStartV13.VisitAuxiliaryFitRMS
