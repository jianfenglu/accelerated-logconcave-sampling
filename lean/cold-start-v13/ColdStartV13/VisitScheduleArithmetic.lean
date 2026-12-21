import ColdStartV13.VisitModerateRunBudget

/-!
# Counting the numerical schedule without a logarithm/ceiling oracle

The proofs of termination mention the desired least exponent/ceiling;
the actual loops do not read those proof terms. Candidate powers,
tests, and increments are charged as explicit scalar operations.
-/

namespace ColdStartV13.VisitScheduleArithmetic

open VisitArithmetic VisitRuleArithmetic Precision Real

noncomputable section

def natMul (v w : ℕ) : Exec ℕ := ⟨v*w,[.mul]⟩

def natPow (v : ℕ) : ℕ → Exec ℕ
  | 0 => Exec.pure 1
  | k+1 => (natPow v k).thenDo fun t => natMul t v

theorem natPow_exact (v k : ℕ) : (natPow v k).value = v^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [natPow, Exec.thenDo, natMul, ih, pow_succ]

theorem natPow_count (v k : ℕ) : (natPow v k).tape.length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [natPow, Exec.thenDo, natMul, ih]

def fitRun (A : ℕ) (u : ℝ) (s : ℕ) : Exec Bool :=
  (natPow 2 s).thenDo fun K =>
    (natMul A A).thenDo fun a2 =>
      if a2 ≤ K then
        (natMul K K).thenDo fun k2 =>
          (powRun K k2).thenDo fun W => ⟨decide (u ≤ W),[.compare,.compare]⟩
      else ⟨false,[.compare]⟩

theorem fitRun_exact (A : ℕ) (u : ℝ) (s : ℕ) :
    (fitRun A u s).value = @decide (fits A u s) (Classical.propDecidable _) := by
  classical
  by_cases h : A*A ≤ 2^s <;>
    simp [fitRun, Exec.thenDo, natPow_exact, natMul, powRun_exact, fits, W, pow_two, h]

theorem fitRun_count (A : ℕ) (u : ℝ) (s : ℕ) :
    (fitRun A u s).tape.length ≤ s+(2^s)^2+4 := by
  by_cases h : A*A ≤ 2^s <;>
    simp [fitRun, Exec.thenDo, natPow_exact, natPow_count, natMul, powRun_cost, h, pow_two] <;> omega

private theorem fitAt (A : ℕ) (u : ℝ) (j : ℕ) :
    (fitRun A u j).value = true ↔ fits A u j := by
  rw [fitRun_exact]
  exact Iff.of_eq (@decide_eq_true_eq (fits A u j) (Classical.propDecidable _))

private theorem failedEarlier (A : ℕ) (u : ℝ) (j : ℕ) (hj : j ≤ depthExponent A u)
    (h : (fitRun A u j).value ≠ true) : j < depthExponent A u := by
  by_contra! hj'
  have heq := hj.antisymm hj'
  exact h ((fitAt A u j).mpr (heq ▸ selected_fit A u))

def dyadicLoop (A : ℕ) (u : ℝ) (j : ℕ) (hj : j ≤ depthExponent A u) : Exec ℕ :=
  if h : (fitRun A u j).value = true then ⟨j,(fitRun A u j).tape⟩
  else
    let hh := failedEarlier A u j hj h
    let rest := dyadicLoop A u (j+1) hh
    ⟨rest.value,(fitRun A u j).tape++[.add]++rest.tape⟩
termination_by depthExponent A u-j
decreasing_by omega

theorem dyadicLoop_exact (A : ℕ) (u : ℝ) (j : ℕ) (hj : j ≤ depthExponent A u) :
    (dyadicLoop A u j hj).value = depthExponent A u := by
  rw [dyadicLoop]
  split
  · rename_i ht
    exact hj.antisymm (by by_contra! ht'; exact selected_minimal A u ht' ((fitAt A u j).mp ht))
  · rename_i ht
    exact dyadicLoop_exact A u (j+1) (failedEarlier A u j hj ht)
termination_by depthExponent A u-j
decreasing_by
  rename_i ht
  have _h := failedEarlier A u j hj ht
  omega

theorem dyadicLoop_count (A : ℕ) (u : ℝ) (j : ℕ) (hj : j ≤ depthExponent A u) :
    (dyadicLoop A u j hj).tape.length ≤
      (depthExponent A u-j+1)*(depthExponent A u+(2^(depthExponent A u))^2+5) := by
  let s := depthExponent A u
  let B := s+(2^s)^2+5
  have hpow : (2^j)^2 ≤ (2^s)^2 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) hj) 2
  have htape : (fitRun A u j).tape.length+1 ≤ B := by
    have hh := fitRun_count A u j
    change j ≤ s at hj
    unfold B
    omega
  rw [dyadicLoop]
  split
  · exact ((Nat.le_succ _).trans htape).trans (Nat.le_mul_of_pos_left _ (by omega))
  · rename_i ht
    have hstrict : j < s := failedEarlier A u j hj ht
    have hr := dyadicLoop_count A u (j+1) (failedEarlier A u j hj ht)
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hplus : s-(j+1)+1+1 = s-j+1 := by omega
    exact (Nat.add_le_add htape hr).trans_eq
      (calc
        _ = (s-(j+1)+1+1)*B := by ring
        _ = _ := by rw [hplus])
termination_by depthExponent A u-j
decreasing_by
  rename_i ht
  have _h := failedEarlier A u j hj ht
  omega

def chooseExponentRun (A : ℕ) (u : ℝ) : Exec ℕ := dyadicLoop A u 0 (Nat.zero_le _)

theorem chooseExponentRun_exact (A : ℕ) (u : ℝ) :
    (chooseExponentRun A u).value = depthExponent A u :=
  dyadicLoop_exact A u 0 _

theorem chooseExponentRun_count (A : ℕ) (u : ℝ) :
    (chooseExponentRun A u).tape.length ≤
      (depthExponent A u+1)*(depthExponent A u+(2^(depthExponent A u))^2+5) := by
  simpa [chooseExponentRun] using dyadicLoop_count A u 0 (Nat.zero_le _)

def ceilingLoop (x : ℝ) (i : ℕ) (_hi : i ≤ ⌈x⌉₊) : Exec ℕ :=
  if h : x ≤ i then ⟨i,[.compare]⟩
  else
    let hstrict := Nat.lt_ceil.mpr (lt_of_not_ge h)
    let rest := ceilingLoop x (i+1) hstrict
    ⟨rest.value,[.compare,.add]++rest.tape⟩
termination_by ⌈x⌉₊-i
decreasing_by
  have _hh := Nat.lt_ceil.mpr (lt_of_not_ge h)
  omega

theorem ceilingLoop_exact (x : ℝ) (i : ℕ) (hi : i ≤ ⌈x⌉₊) :
    (ceilingLoop x i hi).value = ⌈x⌉₊ := by
  rw [ceilingLoop]
  split
  · rename_i h
    exact hi.antisymm (Nat.ceil_le.mpr h)
  · rename_i h
    exact ceilingLoop_exact x (i+1) (Nat.lt_ceil.mpr (lt_of_not_ge h))
termination_by ⌈x⌉₊-i
decreasing_by
  rename_i h
  have _hh := Nat.lt_ceil.mpr (lt_of_not_ge h)
  omega

theorem ceilingLoop_count (x : ℝ) (i : ℕ) (hi : i ≤ ⌈x⌉₊) :
    (ceilingLoop x i hi).tape.length = 2*(⌈x⌉₊-i)+1 := by
  rw [ceilingLoop]
  split
  · rename_i h
    simp only [List.length_cons, List.length_nil]
    have hh := Nat.ceil_le.mpr h
    omega
  · rename_i h
    have hs := Nat.lt_ceil.mpr (lt_of_not_ge h)
    have hh := ceilingLoop_count x (i+1) hs
    simp only [List.length_append, List.length_cons, List.length_nil, hh]
    omega
termination_by ⌈x⌉₊-i
decreasing_by
  rename_i h
  have _hh := Nat.lt_ceil.mpr (lt_of_not_ge h)
  omega

def ceilingRun (x : ℝ) : Exec ℕ := ceilingLoop x 0 (Nat.zero_le _)

theorem ceilingRun_exact (x : ℝ) : (ceilingRun x).value = ⌈x⌉₊ :=
  ceilingLoop_exact x 0 _

theorem ceilingRun_count (x : ℝ) : (ceilingRun x).tape.length = 2*⌈x⌉₊+1 := by
  simpa [ceilingRun] using ceilingLoop_count x 0 (Nat.zero_le _)

structure NumericalParameters where
  q : ℝ
  a : ℝ
  ε₀ : ℝ
  L : ℕ
  ξ : ℝ
  N : ℕ

def quarterRun (K : ℕ) : Exec ℕ := ⟨K/4,[.div]⟩

def parametersRun (A K s : ℕ) (κ : ℝ) : Exec NumericalParameters :=
  (natPow K A).thenDo fun M =>
    (natPow M 4).thenDo fun n =>
      (powRun n K).thenDo fun nK =>
        (opDiv 1 nK).thenDo fun q =>
          (powRun q A).thenDo fun a =>
            (quarterRun K).thenDo fun j =>
              (powRun q j).thenDo fun ε₀ =>
                (natMul K K).thenDo fun k2 =>
                  (natMul s A).thenDo fun l =>
                    (natMul k2 l).thenDo fun L =>
                      (opAdd κ a).thenDo fun z =>
                        (opDiv a z).thenDo fun m =>
                          (opSqrt m).thenDo fun m' =>
                            (opMul (1/32) m').thenDo fun ξ =>
                              (opMul A L).thenDo fun v =>
                                (opDiv v ξ).thenDo fun x =>
                                  (ceilingRun x).thenDo fun N =>
                                    Exec.pure ⟨q,a,ε₀,L,ξ,N⟩

theorem parametersRun_exact (A K s : ℕ) (κ : ℝ) :
    (parametersRun A K s κ).value =
      ⟨q A K,a A K,ε₀ A K,bits A K s,ξ A K κ,steps A K s κ⟩ := by
  simp only [parametersRun, Exec.thenDo, Exec.pure, natPow_exact, powRun_exact, opDiv,
    quarterRun, natMul, opAdd, opSqrt, opMul, ceilingRun_exact, q, a, ε₀, bits, ξ, steps, m, n, M₀,
    one_div, pow_two]

theorem parametersRun_count (A K s : ℕ) (κ : ℝ) :
    (parametersRun A K s κ).tape.length =
      2*A+K+K/4+2*steps A K s κ+16 := by
  simp only [parametersRun, Exec.thenDo, Exec.pure, natPow_exact, natPow_count, powRun_exact, powRun_cost,
    opDiv, quarterRun, natMul, opAdd, opSqrt, opMul, ceilingRun_count, q, a, ξ, steps, m, bits, n, M₀,
    one_div, pow_two, List.length_append, List.length_cons, List.length_nil]
  omega

def selectParametersRun (A : ℕ) (u κ : ℝ) : Exec (ℕ × ℕ × NumericalParameters) :=
  (chooseExponentRun A u).thenDo fun s =>
    (natPow 2 s).thenDo fun K =>
      (parametersRun A K s κ).thenDo fun vars => Exec.pure (K,s,vars)

theorem selectParametersRun_exact (A : ℕ) (u κ : ℝ) :
    let s := depthExponent A u
    let K := 2^s
    (selectParametersRun A u κ).value =
      (K,s,⟨q A K,a A K,ε₀ A K,bits A K s,ξ A K κ,steps A K s κ⟩) := by
  simp only [selectParametersRun, Exec.thenDo, Exec.pure, chooseExponentRun_exact, natPow_exact, parametersRun_exact]

theorem selectParametersRun_count (A : ℕ) (u κ : ℝ) :
    let s := depthExponent A u
    let K := 2^s
    (selectParametersRun A u κ).tape.length ≤
      (s+1)*(s+K^2+5)+s+(2*A+K+K/4+2*steps A K s κ+16) := by
  have h := chooseExponentRun_count A u
  simp only [selectParametersRun, Exec.thenDo, Exec.pure, List.append_nil, List.length_append,
    chooseExponentRun_exact, natPow_exact, natPow_count, parametersRun_count]
  omega


def sizeRun (d : ℕ) (ε : ℝ) : Exec ℝ :=
  (opDiv 1 ε).thenDo fun a => ⟨max (max (d:ℝ) a) 16,[.compare,.compare]⟩

theorem sizeRun_exact (d : ℕ) (ε : ℝ) : (sizeRun d ε).value = size d ε := by
  simp [sizeRun, size, Exec.thenDo, opDiv, one_div]

theorem sizeRun_count (d : ℕ) (ε : ℝ) : (sizeRun d ε).tape.length = 3 := rfl

def completeScheduleRun (A d : ℕ) (ε κ : ℝ) : Exec (ℕ × ℕ × NumericalParameters) :=
  (sizeRun d ε).thenDo fun u => selectParametersRun A u κ

theorem completeScheduleRun_exact (A d : ℕ) (ε κ : ℝ) :
    let s := depthExponent A (size d ε)
    let K := 2^s
    (completeScheduleRun A d ε κ).value =
      (K,s,⟨q A K,a A K,ε₀ A K,bits A K s,ξ A K κ,steps A K s κ⟩) := by
  simp only [completeScheduleRun, Exec.thenDo, sizeRun_exact, selectParametersRun_exact]

theorem completeScheduleRun_count (A d : ℕ) (ε κ : ℝ) (hA : 90 ≤ A) :
    let s := depthExponent A (size d ε)
    let K := 2^s
    (completeScheduleRun A d ε κ).tape.length ≤ (steps A K s κ+1)*n A K^K := by
  let u := size d ε
  let s := depthExponent A u
  let K := (2^s:ℕ)
  let N := steps A K s κ
  let Q₀ := n A K^K
  have hcut : A^2 ≤ K := (selected_fit A u).1
  have hK : 16 ≤ K := (show 16 ≤ A^2 by nlinarith).trans hcut
  have hsK : s ≤ K := Nat.lt_two_pow_self.le
  have hAK : A ≤ K := (Nat.le_self_pow (by decide : 2 ≠ 0) A).trans hcut
  have hk2 : K ≤ K^2 := Nat.le_self_pow (by decide) _
  have hk23 : K^2 ≤ K^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hmain : (s+1)*(s+K^2+5) ≤ 6*K^3 := by
    have h1 : s+1 ≤ 2*K := by omega
    have h2 : s+K^2+5 ≤ 3*K^2 := by omega
    exact (Nat.mul_le_mul h1 h2).trans_eq (by ring)
  have hrem : 3+s+2*A+K+K/4+16 ≤ 7*K := by
    have h4 := Nat.div_le_self K 4
    omega
  have hpoly : 3+(s+1)*(s+K^2+5)+s+(2*A+K+K/4+16) ≤ K^4 := by
    have hf : K^3*16 ≤ K^4 := by
      rw [show K^4 = K^3*K by ring]
      exact Nat.mul_le_mul_left _ hK
    omega
  have hQ : K^4 ≤ Q₀ := by
    have hM : K ≤ M₀ A K := Nat.le_self_pow (by omega) _
    have hn : K^4 ≤ n A K := Nat.pow_le_pow_left hM _
    exact hn.trans (Nat.le_self_pow (by omega) _)
  have hQ' : 2 ≤ Q₀ := ((show 2 ≤ K by omega).trans (Nat.le_self_pow (by decide) _)).trans hQ
  have hN : 2*N ≤ N*Q₀ := by rw [Nat.mul_comm 2 N]; exact Nat.mul_le_mul_left _ hQ'
  have hb : (selectParametersRun A u κ).tape.length ≤ (s+1)*(s+K^2+5)+s+(2*A+K+K/4+2*N+16) :=
    selectParametersRun_count A u κ
  simp only [completeScheduleRun, Exec.thenDo, sizeRun_exact, sizeRun_count, List.length_append]
  change 3+(selectParametersRun A u κ).tape.length ≤ (N+1)*Q₀
  rw [Nat.add_mul, one_mul]
  omega


end
end ColdStartV13.VisitScheduleArithmetic
