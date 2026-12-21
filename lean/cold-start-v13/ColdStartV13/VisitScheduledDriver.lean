import ColdStartV13.VisitScheduleArithmetic

/-!
# Scheduled moderate-condition exact model

Consumes an indexed supply of elementary Gaussian realizations. No caller
must provide a list of the right length: finite draw frames are generated
from the computed precision and iteration schedule. Gaussian acquisitions
are in the driver tapes, not inferred from a probability claim about this
deterministic evaluation. The high-κ dispatch remains separate.
-/

namespace ColdStartV13.VisitScheduledDriver

open VisitArithmetic VisitModerateRunBudget VisitScheduleArithmetic VisitController
open VisitProjectionWeights Precision

noncomputable section

structure PhysicalSupply (p d : ℕ) where
  g₁ : ℝ
  g₂ : ℝ
  base : ℕ → Vec d
  fresh : Noise p d
  position : Vec d
  refresh : Vec d

structure DecoderSupply (p d : ℕ) where
  root : Vec d
  base : ℕ → Vec d
  fresh : Noise p d
  smooth : Vec d

structure Supply (d : ℕ) where
  firstX : Vec d
  firstP : Vec d
  step : (p : ℕ) → ℕ → PhysicalSupply p d
  finish : (p : ℕ) → DecoderSupply p d

def physicalFrame {p d : ℕ} (H : ℕ) (r : PhysicalSupply p d) : PhysicalDraws p d :=
  ⟨r.g₁,r.g₂,List.ofFn (fun i : Fin ((physicalWeights p H).length+2) => r.base i.val),
    r.fresh,r.position,r.refresh⟩

def decoderFrame {p d : ℕ} (k : ℕ) (r : DecoderSupply p d) : DecoderDraws p d :=
  ⟨r.root,List.ofFn (fun i : Fin k => r.base i.val),r.fresh,r.smooth⟩

def frames {p d : ℕ} (H N : ℕ) (step : ℕ → PhysicalSupply p d) : List (PhysicalDraws p d) :=
  List.ofFn fun i : Fin N => physicalFrame H (step i.val)

theorem frames_length {p d : ℕ} (H N : ℕ) (step : ℕ → PhysicalSupply p d) :
    (frames H N step).length = N := by simp [frames]

theorem frame_base_length {p d : ℕ} (H N : ℕ) (step : ℕ → PhysicalSupply p d)
    (r : PhysicalDraws p d) (h : r ∈ frames H N step) :
    r.base.length = (physicalWeights p H).length+2 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  simp [physicalFrame]

theorem decoderFrame_base_length {p d : ℕ} (k : ℕ) (r : DecoderSupply p d) :
    (decoderFrame k r).base.length = k := by simp [decoderFrame]

def runWithParameters {d : ℕ} (A : ℕ) (LU : ℝ) (xstar : Vec d)
    (gradient : Vec d → Vec d) (source : Supply d) (values : ℕ × ℕ × NumericalParameters) :
    Exec (Vec d × Call) :=
  let K := values.1
  let s := values.2.1
  let vals := values.2.2
  let p := s*A
  let H := K/2
  moderateScaledRun vals.q vals.L vals.ξ vals.a LU vals.ε₀ (H-1) gradient
    (frames H vals.N (source.step p)) source.firstX source.firstP xstar (decoderFrame (H-1) (source.finish p))

def scheduledRun {d : ℕ} (A : ℕ) (ε κ LU : ℝ) (xstar : Vec d) (gradient : Vec d → Vec d)
    (source : Supply d) : Exec (Vec d × Call) :=
  (completeScheduleRun A d ε κ).thenDo (runWithParameters A LU xstar gradient source)

attribute [local irreducible] moderateScaledRun completeScheduleRun frames decoderFrame allowance steps n
set_option maxHeartbeats 100000 in
theorem scheduledRun_allowance {d : ℕ} (A : ℕ) (ε κ LU : ℝ) (xstar : Vec d)
    (gradient : Vec d → Vec d) (source : Supply d) (hA : 90 ≤ A) (hd : 1 ≤ d) (hκ : 1 ≤ κ) :
    let R := scheduledRun A ε κ LU xstar gradient source
    (R.value.2.gradientCount : ℝ) ≤ allowance A (size d ε) κ ∧
      ((R.tape.length+(3*d)*R.value.2.gradientCount:ℕ):ℝ) ≤
        (11*d:ℝ)*allowance A (size d ε) κ := by
  let u := size d ε
  let s := depthExponent A u
  let K := (2^s:ℕ)
  let H := K/2
  let N := steps A K s κ
  let drawn := frames H N (source.step (s*A))
  let last := decoderFrame (H-1) (source.finish (s*A))
  let R := moderateScaledRun (q A K) (bits A K s) (ξ A K κ) (a A K) LU (ε₀ A K)
    (H-1) gradient drawn source.firstX source.firstP xstar last
  have hcut : A^2 ≤ K := (selected_fit A u).1
  have hK : 16 ≤ K := (show 16 ≤ A^2 by nlinarith).trans hcut
  have hmod : (R.value.2.gradientCount : ℝ) ≤ allowance A u κ ∧
      ((R.tape.length+(3*d)*R.value.2.gradientCount:ℕ):ℝ) ≤ (10*d:ℝ)*allowance A u κ :=
    @moderateScaledRun_allowance A K s d u κ hA hK rfl hcut hd rfl hκ
      (ξ A K κ) (a A K) LU (ε₀ A K) gradient drawn source.firstX source.firstP xstar last
      (frames_length H N (source.step (s*A)))
      (fun r hr => frame_base_length H N (source.step (s*A)) r hr)
      (decoderFrame_base_length (H-1) (source.finish (s*A)))
  have hsetup : (completeScheduleRun A d ε κ).tape.length ≤ (N+1)*n A K^K :=
    completeScheduleRun_count A d ε κ hA
  have hA' : 1 ≤ A := by omega
  have hB : (((N+1)*n A K^K:ℕ):ℝ) ≤ allowance A u κ := by
    rw [Nat.cast_mul]
    exact allowance_bound (show s = depthExponent A u from rfl) (show K = 2^s from rfl) hK hA' hκ
  have hsum : ((completeScheduleRun A d ε κ).tape.length : ℝ) ≤ allowance A u κ :=
    (show ((completeScheduleRun A d ε κ).tape.length:ℝ) ≤ (((N+1)*n A K^K:ℕ):ℝ) from by exact_mod_cast hsetup).trans hB
  have hpos : 0 ≤ allowance A u κ := (by positivity : (0:ℝ) ≤ (((N+1)*n A K^K:ℕ):ℝ)).trans hB
  have hparams : (completeScheduleRun A d ε κ).value =
      (K,s,⟨q A K,a A K,ε₀ A K,bits A K s,ξ A K κ,N⟩) :=
    completeScheduleRun_exact A d ε κ
  have hR : runWithParameters A LU xstar gradient source (completeScheduleRun A d ε κ).value = R := by
    rw [hparams]
    rfl
  simp only [scheduledRun, Exec.thenDo, hR, List.length_append]
  refine ⟨hmod.1,?_⟩
  rw [Nat.add_assoc, Nat.cast_add]
  have hde : (1:ℝ) ≤ d := by exact_mod_cast hd
  calc
    _ ≤ allowance A u κ + (10*d:ℝ)*allowance A u κ := add_le_add hsum hmod.2
    _ ≤ (d:ℝ)*allowance A u κ + (10*d:ℝ)*allowance A u κ := by
      have hh := mul_le_mul_of_nonneg_right hde hpos
      rw [one_mul] at hh
      exact add_le_add hh le_rfl
    _ = _ := by ring

end
end ColdStartV13.VisitScheduledDriver
