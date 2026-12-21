import ColdStartV13.VisitNativeChronologicalBridge
import ColdStartV13.VisitStackActualRelativeLog
import ColdStartV13.VisitComplementDensity
import ColdStartV13.VisitFreshJointScore
import ColdStartV13.VisitStackParallelAtoms
import ColdStartV13.VisitTraceExtension
import ColdStartV13.VisitStackObservedLagSum
import ColdStartV13.VisitStackTapeLagRouting

namespace ColdStartV13.VisitStackNativeComplementFactor
open Finset MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitStackParallelDet ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitStackConditionalReference ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackFlatRows ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackArrayRows ColdStartV13.VisitStackActualReferenceProduct
open ColdStartV13.VisitStackActualRelativeLog ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitFreshPullback ColdStartV13.GaussianPosterior
open private gaussianPDF'_pos from ColdStartV13.VisitFreshPullback
open private log_prior from ColdStartV13.VisitFreshJointScore
open scoped BigOperators ContDiff
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "T" => Tape X n

/-- Chronological selection followed by reinsertion is the actual
orthogonal coordinate projection on the tagged Euclidean tape. -/
theorem pythag (r : Slots m n) (hr : r.rows.Nodup) (x : X) (a : A) :
    let z := unpack (r.pack (x,a))
    let u := fillArray r z
    ‖a‖^2=‖flatten (d:=d) z‖^2+‖a-u‖^2 := by
  intro z u
  rw [←fill_energy r hr z,full_energy a,full_energy u,full_energy (a-u),←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [map_sub]
  by_cases hi : i∈r.rows
  · obtain ⟨j,rfl⟩ := rows_label r i hi
    have hz : readBlock (label r j) u=readBlock (label r j) a :=
      (fill_capture r hr z j).trans (read_pack r (x,a) j)
    rw [hz,sub_self,norm_zero,zero_pow (by decide : 2≠0),add_zero]
  · rw [show readBlock i u=0 from fill_off r z i hi,sub_zero,norm_zero,
         zero_pow (by decide : 2≠0),zero_add]

private def c (E₀ : Type*) [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] : ℝ :=
  Real.log (((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E₀)

private theorem c_native :
    c X=Real.log (prefactor X 1) := by
  unfold c prefactor
  norm_num

theorem log_std (a : A) :
    Real.log (stdDensity a)=c A-‖a‖^2/2 := by
  unfold stdDensity c
  rw [Real.log_mul (by positivity [Real.pi_pos]) (Real.exp_pos _).ne',Real.log_exp]
  ring

set_option maxHeartbeats 600000 in
/-- The product Gaussian on the selected chronological tape has a
genuine unscaled Hilbert norm, even though its recursive Banach product
uses a max norm internally for the derivative kernel. -/
theorem log_chrono (z : T) :
    Real.log (gammaTape z)=(2*(n:ℝ)+1)*c X-‖flatten (d:=d) (unpack z)‖^2/2 := by
  induction n with
  | zero =>
    change Real.log (gaussianPDF' z.2)=(2*((0:ℕ):ℝ)+1)*c X-‖flatten (n:=0) (d:=d) z.2‖^2/2
    have hh := flatten_energy (n:=0) (d:=d) z.2
    change ‖flatten (n:=0) (d:=d) z.2‖^2=∑ _ : Unit,‖z.2‖^2 at hh
    have hE : ‖flatten (n:=0) (d:=d) z.2‖^2=‖z.2‖^2 := by
      simpa only [Fintype.sum_unique] using hh
    simp only [log_prior,c_native,hE,Nat.cast_zero,mul_zero,zero_add,one_mul]
  | succ n ih =>
    have hA := flatten_energy (d:=d) (unpack z)
    have hB := flatten_energy (d:=d) (unpack z.1)
    change ‖flatten (d:=d) (unpack z)‖^2 =
      ∑ k : Idx n⊕Bool,‖read (n:=n+1) k (unpack z)‖^2 at hA
    rw [Fintype.sum_sum_type,Fintype.sum_bool] at hA
    have hA' : ‖flatten (n:=n+1) (d:=d) (unpack z)‖^2 =
        (∑ i : Idx n, ‖VisitStackArrayRows.read i (unpack z.1)‖^2)+
          (‖z.2.2‖^2+‖z.2.1‖^2) := hA
    have hE : ‖flatten (n:=n+1) (d:=d) (unpack z)‖^2 =
        ‖flatten (n:=n) (d:=d) (unpack z.1)‖^2+‖z.2.1‖^2+‖z.2.2‖^2 := by
      linarith only [hA',hB]
    change Real.log (gammaTape z.1*(gaussianPDF' z.2.1*gaussianPDF' z.2.2))=_
    rw [Real.log_mul (gamma_positive z.1).ne'
      (mul_pos (gaussianPDF'_pos _ ) (gaussianPDF'_pos _)).ne',
      Real.log_mul (gaussianPDF'_pos _).ne' (gaussianPDF'_pos _).ne',
      log_prior,log_prior,←c_native,ih z.1,Nat.cast_succ,hE]
    ring

/-- Exact complement factor of the original ambient Gaussian. No
artificial standard Gaussian on the selected covector's Banach norm
or unproved product-law assumption is used. -/
theorem ambient_factor (r : Slots m n) (hr : r.rows.Nodup) (x : X) (a : A) :
    let z := r.pack (x,a)
    let u := a-fillArray r (unpack z)
    stdDensity a=gammaTape z * Real.exp (c A-(2*(n:ℝ)+1)*c X-‖u‖^2/2) := by
  intro z u
  have h := pythag r hr x a
  change ‖a‖^2=‖flatten (d:=d) (unpack z)‖^2+‖u‖^2 at h
  apply Real.log_injOn_pos (stdDensity_pos _) (mul_pos (gamma_positive z) (Real.exp_pos _))
  rw [log_std,Real.log_mul (gamma_positive z).ne' (Real.exp_pos _).ne',Real.log_exp,log_chrono]
  linarith
theorem fill_ignores_position (r : Slots m n) (x : X) (a : Array X n) :
    (r.fill (pack x a)).2=(r.fill (pack 0 a)).2 := by
  induction r with
  | root => rfl
  | next r w g ih =>
    change (r.fill (pack x a.1)).2+((atom w a.2.1).2+(atom g a.2.2).2)=
      (r.fill (pack 0 a.1)).2+((atom w a.2.1).2+(atom g a.2.2).2)
    rw [ih]

theorem fill_array (r : Slots m n) (z : X×A) :
    (r.fill (r.pack z)).2=fillArray r (unpack (r.pack z)) := by
  rw [show r.pack z=pack z.1 (unpack (r.pack z)) from packs_position r z] at ⊢
  simp only [unpack_pack]
  trans (r.fill (pack 0 (unpack (r.pack z)))).2
  · exact fill_ignores_position r z.1 (unpack (r.pack z))
  · change (r.fill (pack 0 (unpack (r.pack z)))).2=
      (r.fill (packCLM n (0,unpack (r.pack z)))).2
    rw [packCLM_apply]

private theorem origin_pack (x : X) (v : Array X n) : origin (pack x v)=x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih v.1

def gaussianComplement (r : Slots m n) (z : LinearMap.ker (r.pack (d:=d)).toLinearMap) : ℝ :=
  Real.exp (c A-(2*(n:ℝ)+1)*c X-‖z.val.2‖^2/2)

theorem gaussianComplement_pos (r : Slots m n) (z : LinearMap.ker (r.pack (d:=d)).toLinearMap) :
    0<gaussianComplement r z := Real.exp_pos _

/-- Specialization of the untouched complement factor at the precise
physical split required by the full tagged-array relative likelihood. -/
theorem actual_ref (r : Slots m n) (hr : r.rows.Nodup) (ν : Measure X) (y : X×A) :
    let D := VisitStackParallelDet.split (r.pack (d:=d)) r.fill (pack_fill r hr)
    heat ν 1 y.1*stdDensity y.2=rawRef ν (r.pack y)*gaussianComplement r (D y).2 := by
  intro D
  have hO : origin (r.pack y)=y.1 := by
    calc
      _ = origin (pack y.1 (unpack (r.pack y))) := congrArg origin (packs_position r y)
      _ = _ := origin_pack _ _
  have hC : ((D y).2.val).2=y.2-fillArray r (unpack (r.pack y)) := by
    change y.2-(r.fill (r.pack y)).2=_
    rw [fill_array]
  change heat ν 1 y.1*stdDensity y.2=
    (heat ν 1 (origin (r.pack y))*gammaTape (r.pack y))*gaussianComplement r (D y).2
  rw [hO,gaussianComplement,hC]
  rw [ambient_factor r hr y.1 y.2]
  ring

end
end ColdStartV13.VisitStackNativeComplementFactor
#print axioms ColdStartV13.VisitStackNativeComplementFactor.pythag
#print axioms ColdStartV13.VisitStackNativeComplementFactor.ambient_factor
#print axioms ColdStartV13.VisitStackNativeComplementFactor.actual_ref

