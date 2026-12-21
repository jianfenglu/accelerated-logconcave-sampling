import ColdStartV13.VisitScheduledKernel
import ColdStartV13.VisitInitialTableArithmetic

/-!
# Pathwise accounting of the charged preparatory work across all calls

This replays the controller's branching and decoder prefix to sum the
already verified `prepareRun` tapes. It omits output return/routing,
reference lookup/comparison overhead, Gaussian acquisition, and the
outer impulse/conditioning and rescaling steps.
-/

namespace ColdStartV13.VisitPreparedWork

open Finset Real VisitArithmetic VisitController VisitLocalKernel VisitStorageBridge
open VisitScheduledKernel Precision VisitGrid

noncomputable section

/-- Accounting only: the result of prepare is used to select the future
configurations. Child numerical results are obtained from the same
recursive references as in the controller, not charged twice here. -/
def preparedWork {p d : ℕ} (q L : ℝ) (gradient : Vec d → Vec d) (noise : Noise p d) :
    ℕ → Config p d → ℕ
  | 0, _ => 0
  | k+1, cfg =>
    let rs := runningRefs q L gradient noise k cfg
    let G := readGain noise cfg
    let N := noise cfg.path .shift
    let σ₂ := ForceTree.noiseVariance (outputWeight p) k
    let prep := prepareRun q L σ₂ cfg rs N G
    let table := gridRows q L cfg prep.value.1 G
    let refWork := (activeRefs cfg.row).map fun aw =>
      ((referCfg cfg aw.1).map (preparedWork q L gradient noise k)).getD 0
    let outWork := if cfg.task = .decode then
      [preparedWork q L gradient noise k (outputCfg cfg table 0)]
      else
      (List.finRange ((2^p)^2+1)).map fun i =>
        preparedWork q L gradient noise k (outputCfg cfg table i)
    prep.tape.length + refWork.sum + outWork.sum

private theorem list_sum_bound (xs : List ℕ) (B : ℕ) (h : ∀ x ∈ xs, x ≤ B) :
    xs.sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    have hx := h x List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem preparedWork_live {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s)
    (hcut : A^2 ≤ K) (hd : 1 ≤ d) (gradient : Vec d → Vec d) (noise : Noise (s*A) d)
    (fuel depth : ℕ) (cfg : Config (s*A) d) (h : Live A K s d depth cfg)
    (hdepth : fuel+depth+1 = K/2) :
    preparedWork (q A K) (bits A K s) gradient noise fuel cfg ≤
      d*(n A K)^6 * (VisitCost.fan (2^(s*A)) (K/2))^fuel := by
  let q₀ := q A K
  let L : ℝ := bits A K s
  let M := (2^(s*A):ℕ)
  let H := K/2
  let B := VisitCost.fan M H
  let b := d*(n A K)^6
  have P := VisitCoefficients.fixed_parameters hA hK hdy hcut
  have hA' : 18 ≤ A := by omega
  induction fuel generalizing depth cfg with
  | zero => simp [preparedWork]
  | succ k ih =>
    have hdp : depth+1 < H := by dsimp [H]; omega
    have hk : k = K/2-(depth+2) := by omega
    have hs := live_scope_bound h P hA'
    have hg := (h.ready P hA').good
    let rs := runningRefs q₀ L gradient noise k cfg
    let G := readGain noise cfg
    let N := noise cfg.path .shift
    let σ₂ := ForceTree.noiseVariance (outputWeight (s*A)) k
    let prep := prepareRun q₀ L σ₂ cfg rs N G
    let table := gridRows q₀ L cfg prep.value.1 G
    let refs := (activeRefs cfg.row).map fun aw =>
      ((referCfg cfg aw.1).map (preparedWork q₀ L gradient noise k)).getD 0
    let outs := if cfg.task = .decode then
      [preparedWork q₀ L gradient noise k (outputCfg cfg table 0)]
      else
      (List.finRange ((2^(s*A))^2+1)).map fun i =>
        preparedWork q₀ L gradient noise k (outputCfg cfg table i)
    have hprep : prep.tape.length ≤ b := by
      have hq := actualPrepare_cost h hA hK hdy hcut hd hdp gradient noise
      unfold prep rs G N σ₂ actualPrepare at *
      rw [← hk] at hq
      exact hq
    have hrefs : refs.sum ≤ refs.length*(b*B^k) := by
      apply list_sum_bound
      intro n hn
      obtain ⟨aw, _, rfl⟩ := List.mem_map.mp hn
      cases hh : referCfg cfg aw.1 with
      | none => simp
      | some cfg' =>
        simpa [hh] using
          ih (depth+1) cfg' (h.reference aw.1 hh hdp) (by omega)
    have houts : outs.sum ≤ outs.length*(b*B^k) := by
      apply list_sum_bound
      intro n hn
      have hl (i : Clock (s*A)) :
          preparedWork q₀ L gradient noise k (outputCfg cfg table i) ≤ b*B^k :=
        ih (depth+1) _ (h.output prep.value.1 G i hdp) (by omega)
      by_cases happy : cfg.task = .decode
      · simp only [outs, ite_eq_left happy, List.mem_singleton] at hn
        simpa only [hn] using hl 0
      · simp only [outs, ite_eq_right happy, List.mem_map] at hn
        obtain ⟨i, _, rfl⟩ := hn
        exact hl i
    have hrc : refs.length ≤ H*blockSize (s*A) := by
      simp only [refs, List.length_map]
      exact (activeRefs_bound cfg hg).trans (Nat.mul_le_mul_right _ (by dsimp [H]; omega))
    have hoc : outs.length ≤ M^2+1 := by
      by_cases hh : cfg.task = .decode
      · simp [outs, hh]
      · simp [outs, hh, M]
    have hsum : 1+refs.length+outs.length ≤ B := by
      have hB : B = 1+H*blockSize (s*A)+(M^2+1) := by
        unfold B VisitCost.fan blockSize M
        ring
      rw [hB]
      omega
    have hone : 1 ≤ B^k := by
      exact Nat.pow_pos (Nat.zero_lt_succ _)
    rw [preparedWork]
    change prep.tape.length+refs.sum+outs.sum ≤ b*B^(k+1)
    calc
      _ ≤ b*B^k + refs.length*(b*B^k) + outs.length*(b*B^k) :=
        Nat.add_le_add (Nat.add_le_add (hprep.trans (by simpa using Nat.mul_le_mul_left b hone)) hrefs) houts
      _ = (1+refs.length+outs.length)*(b*B^k) := by ring
      _ ≤ B*(b*B^k) := Nat.mul_le_mul_right _ hsum
      _ = _ := by ring

def physicalPreparedCost {p d : ℕ} (q L : ℝ) (fuel : ℕ) (X Z : Vec d)
    (gradient : Vec d → Vec d) (noise : Noise p d) : ℕ :=
  (VisitInitialTableArithmetic.initialTableRun p).tape.length +
    ((rootIndices p).map fun i => preparedWork q L gradient noise fuel (initialCfg .physical X Z i)).sum

def decoderPreparedCost {p d : ℕ} (q L : ℝ) (fuel : ℕ) (X Z : Vec d)
    (gradient : Vec d → Vec d) (noise : Noise p d) : ℕ :=
  (VisitInitialTableArithmetic.initialTableRun p).tape.length +
    preparedWork q L gradient noise fuel (initialCfg .decode X Z (firstRoot p))

theorem traversal_part_bound {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s)
    (hcut : A^2 ≤ K) (hd : 1 ≤ d) :
    n A K ^ 4 + d * n A K ^ 6 * VisitCost.fan (2^(s*A)) (K/2)^(K/2) ≤ d*n A K^K := by
  have ha : 1 ≤ A := by omega
  have hK' : 1 ≤ K := by omega
  have hn : 2 ≤ n A K := by
    have hM : K ≤ M₀ A K := Nat.le_self_pow (by omega) _
    exact ((show 2 ≤ K by omega).trans hM).trans (Nat.le_self_pow (by decide) _)
  have hbig : 32 ≤ K := (show 32 ≤ A^2 by nlinarith).trans hcut
  have h4 := Nat.mod_eq_zero_of_dvd (four_dvd hK hdy)
  have hf : VisitCost.fan (2^(s*A)) (K/2)^(K/2) ≤ (n A K)^(3*(K/4)) := by
    rw [← M₀_dyadic hdy, M₀, n, M₀]
    exact VisitCost.fan_pow_le (by omega) h4 ha
  let m := n A K
  have h1 : m^4 ≤ d*m^(K-1) :=
    (Nat.pow_le_pow_right (by omega : 0 < m) (show 4 ≤ K-1 by omega)).trans
      (Nat.le_mul_of_pos_left _ hd)
  have h2 : 6+3*(K/4) ≤ K-1 := by omega
  calc
    _ ≤ m^4+d*m^6*m^(3*(K/4)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hf) _
    _ = m^4+d*m^(6+3*(K/4)) := by ring
    _ ≤ d*m^(K-1)+d*m^(K-1) := Nat.add_le_add h1
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h2))
    _ ≤ d*m^(K-1)*m := by
      rw [← mul_two]
      exact Nat.mul_le_mul_left _ hn
    _ = _ := by rw [Nat.mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ K)]

theorem physicalPreparedCost_bound {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s)
    (hcut : A^2 ≤ K) (hd : 1 ≤ d) (X Z : Vec d) (gradient : Vec d → Vec d) (noise : Noise (s*A) d) :
    physicalPreparedCost (q A K) (bits A K s) (K/2-1) X Z gradient noise ≤ d*n A K^K := by
  let b := d*n A K^6
  let B := VisitCost.fan (2^(s*A)) (K/2)
  let roots := (rootIndices (s*A)).map fun i =>
    preparedWork (q A K) (bits A K s) gradient noise (K/2-1) (initialCfg .physical X Z i)
  have hsz : roots.length ≤ B := by
    have hl : (rootIndices (s*A)).length ≤ (2^(s*A))^2+1 :=
      (List.length_filter_le _ _).trans_eq List.length_finRange
    simp only [roots, List.length_map]
    exact hl.trans (by unfold B VisitCost.fan; omega)
  have hsum : roots.sum ≤ roots.length*(b*B^(K/2-1)) := by
    apply list_sum_bound
    intro n hn
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hn
    exact preparedWork_live hA hK hdy hcut hd gradient noise _ 0 _
      (.root .physical X Z i) (by omega)
  have htot : roots.sum ≤ b*B^(K/2) := by
    have he : B^(K/2) = B^(K/2-1)*B := by
      conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ K/2 by omega)]
      rw [pow_succ]
    exact (hsum.trans (Nat.mul_le_mul_right _ hsz)).trans_eq (by rw [he]; ring)
  have hp : 4 ≤ s*A := (exponent_ge_four hK hdy).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hinit := VisitInitialTableArithmetic.initialTableRun_n4 (s*A) hp
  rw [← M₀_dyadic hdy] at hinit
  change (VisitInitialTableArithmetic.initialTableRun (s*A)).tape.length + roots.sum ≤ _
  exact (add_le_add hinit htot).trans (traversal_part_bound hA hK hdy hcut hd)

theorem decoderPreparedCost_bound {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s)
    (hcut : A^2 ≤ K) (hd : 1 ≤ d) (X Z : Vec d) (gradient : Vec d → Vec d) (noise : Noise (s*A) d) :
    decoderPreparedCost (q A K) (bits A K s) (K/2-1) X Z gradient noise ≤ d*n A K^K := by
  let B := VisitCost.fan (2^(s*A)) (K/2)
  have hwork := preparedWork_live hA hK hdy hcut hd gradient noise (K/2-1) 0 _
    (.root .decode X Z (firstRoot (s*A))) (by omega)
  have htot := hwork.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (show 0 < B by unfold B VisitCost.fan; omega) (show K/2-1 ≤ K/2 by omega)))
  have hp : 4 ≤ s*A := (exponent_ge_four hK hdy).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hinit := VisitInitialTableArithmetic.initialTableRun_n4 (s*A) hp
  rw [← M₀_dyadic hdy] at hinit
  exact (add_le_add hinit htot).trans (traversal_part_bound hA hK hdy hcut hd)

def runPreparedCost {A K s d : ℕ} (κ : ℝ) (gradient : Vec d → Vec d)
    (X Z : Fin (steps A K s κ+1) → Vec d)
    (noise : Fin (steps A K s κ+1) → Noise (s*A) d) : ℕ :=
  ∑ i, if i.val = steps A K s κ then
    decoderPreparedCost (q A K) (bits A K s) (K/2-1) (X i) (Z i) gradient (noise i)
    else physicalPreparedCost (q A K) (bits A K s) (K/2-1) (X i) (Z i) gradient (noise i)

theorem runPreparedCost_bound {A K s d : ℕ} {u κ : ℝ} (hA : 90 ≤ A) (hK : 16 ≤ K)
    (hdy : K = 2^s) (hcut : A^2 ≤ K) (hd : 1 ≤ d) (hs : s = depthExponent A u)
    (hκ : 1 ≤ κ) (gradient : Vec d → Vec d) (X Z : Fin (steps A K s κ+1) → Vec d)
    (noise : Fin (steps A K s κ+1) → Noise (s*A) d) :
    (runPreparedCost κ gradient X Z noise : ℝ) ≤ (d:ℝ)*allowance A u κ := by
  have hi (i : Fin (steps A K s κ+1)) :
      (if i.val = steps A K s κ then
        decoderPreparedCost (q A K) (bits A K s) (K/2-1) (X i) (Z i) gradient (noise i)
        else physicalPreparedCost (q A K) (bits A K s) (K/2-1) (X i) (Z i) gradient (noise i)) ≤
        d*n A K^K := by
    split
    · exact decoderPreparedCost_bound hA hK hdy hcut hd _ _ _ _
    · exact physicalPreparedCost_bound hA hK hdy hcut hd _ _ _ _
  have hn : runPreparedCost κ gradient X Z noise ≤ (steps A K s κ+1)*(d*n A K^K) := by
    unfold runPreparedCost
    convert (sum_le_card_nsmul univ _ _ (fun i _ => hi i)) using 1
    simp
  calc
    _ ≤ ((steps A K s κ+1:ℕ):ℝ) * ((d*n A K^K:ℕ):ℝ) := by exact_mod_cast hn
    _ = (d:ℝ)*(((steps A K s κ+1:ℕ):ℝ)*Q A K) := by rw [Nat.cast_mul, Q]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (allowance_bound hs hdy hK (by omega) hκ) (by positivity)

end
end ColdStartV13.VisitPreparedWork
