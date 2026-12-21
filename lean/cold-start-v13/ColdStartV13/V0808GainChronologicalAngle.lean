import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainMaximumReadback
import ColdStartV13.VisitCoefficientPhysicalPath
import ColdStartV13.VisitCoefficientRetainedRows
import ColdStartV13.VisitLengthEnds

/-! The chronological angular grade. All physical ancestors use W
and the fixed initial slot; only the last genuine auxiliary G tag can
contribute against the wide reduction. The cutoff price does not turn
the leading small angular term against M into an error against T. -/
namespace ColdStartV13.V0808GainChronologicalAngle
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction reduced bare_sq)
open ColdStartV13.ClockScheduledTableAddresses (scheduled_count_and_floor)
open ColdStartV13.VisitCoefficientRetainedRows (nodeSlot)
open ColdStartV13.VisitGrid (θAt tilt_abs)
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.V0808GainMaximumReadback (Path t₀)
open ColdStartV13.VisitLengthEnds (cutoffConstant)
open scoped BigOperators
noncomputable section
variable {d : ℕ}

/-- Last physical G coefficient of the original address times its
literal retained reduction coefficient (excluding the length factor).
It vanishes at a root, a true output, and the entering path. -/
def coefficient (C : Data d) (r : Path C) : ℝ :=
  match r.row with
  | some (some (i,some (a,some (some k)))) =>
    radius C.q i.val (List.ofFn a.2)*θAt C.p (C.q^2) C.L k*
      reduced C.p C.H r.red (nodeSlot C i a)
  | _ => 0

theorem reduced_abs (C : Data d) (ζ : Reduction C.p C.H)
    (j : Fin (ClockScheduledRetainedColumn.size C.p C.H)) :
    |reduced C.p C.H ζ j|≤1 := by
  have h := VisitCoefficientPhysicalPath.bare_mass C.p1 ζ
  change (∑ i,(ClockScheduledRetainedColumn.bare C.p C.H ζ i)^2)≤2 at h
  rw [bare_sq] at h
  have hrow := Finset.single_le_sum
    (s:=Finset.univ) (f:=fun i=>(reduced C.p C.H ζ i)^2)
    (fun _ _=>sq_nonneg _) (Finset.mem_univ j)
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
  rw [sq_abs,one_pow]
  linarith only [h,hrow]

theorem coefficient_abs (C : Data d) (r : Path C) : |coefficient C r|≤C.q^4 := by
  have hq : 0≤C.q^4 := by positivity
  cases hr : r.row with
  | none => simpa only [coefficient,hr,abs_zero] using hq
  | some j =>
    cases j with
    | none => simpa only [coefficient,hr,abs_zero] using hq
    | some j =>
      obtain ⟨i,a⟩ := j
      cases a with
      | none => simpa only [coefficient,hr,abs_zero] using hq
      | some z =>
        obtain ⟨a,b⟩ := z
        cases b with
        | none => simpa only [coefficient,hr,abs_zero] using hq
        | some k =>
          cases k with
          | none => simpa only [coefficient,hr,abs_zero] using hq
          | some k =>
            have hRadius := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
            have hL : (1:ℝ)≤C.L := by exact_mod_cast C.pars.2.2
            have hnode := QuadratureError.node_mem_unitInterval (2^C.p) k.2.2
            have htilt : |θAt C.p (C.q^2) C.L k|≤C.q^4 := by
              have h := tilt_abs (R₀:=C.q^2) (zero_lt_one.trans_le hL) hnode.1 hnode.2
              change |θAt C.p (C.q^2) C.L k|≤(C.q^2)^2/(C.L:ℝ) at h
              exact h.trans (by rw [←pow_mul]; exact div_le_self hq hL)
            simp only [coefficient,hr,abs_mul,abs_of_nonneg hRadius.1.le]
            calc
              _ ≤ (1:ℝ)*C.q^4*1 :=
                mul_le_mul (mul_le_mul hRadius.2 htilt (abs_nonneg _) (by norm_num))
                  (reduced_abs C r.red _) (abs_nonneg _) (by positivity)
              _ = _ := by ring

private theorem cutoff_bound (C : Data d) : cutoffConstant C.L+1≤(C.n:ℝ)^5 := by
  have hk : 32≤C.k := by have := C.hA; have := C.cut; nlinarith
  have hkR : (32:ℝ)≤C.k := by exact_mod_cast hk
  have hk₀ : 0≤(C.k:ℝ) := by positivity
  have hL : (C.L:ℝ)≤(C.k:ℝ)^3 := by
    exact_mod_cast (Precision.bits_le C.k16 (s:=C.s) rfl C.cut)
  have hn : (C.k:ℝ)^4≤C.n := by
    have ha : C.A≠0 := by have := C.hA; omega
    have he : C.k≤C.k^C.A := Nat.le_self_pow ha C.k
    exact_mod_cast Nat.pow_le_pow_left he 4
  have hK : 14400*(64:ℝ)^4+1≤(C.k:ℝ)^8 :=
    (by norm_num : 14400*(64:ℝ)^4+1≤32^8).trans (pow_le_pow_left₀ (by norm_num) hkR _)
  have h1 : (1:ℝ)≤(C.k:ℝ)^12 := one_le_pow₀ (by linarith only [hkR])
  unfold cutoffConstant
  calc
    _ ≤ 14400*(64*(C.k:ℝ)^3)^4+1 := by
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hL (by norm_num)) _
    _ ≤ (14400*(64:ℝ)^4+1)*(C.k:ℝ)^12 := by
      have he : 14400*(64*(C.k:ℝ)^3)^4=14400*(64:ℝ)^4*(C.k:ℝ)^12 := by ring
      rw [he,add_mul,one_mul]
      exact add_le_add_right h1 _
    _ ≤ (C.k:ℝ)^8*(C.k:ℝ)^12 := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = ((C.k:ℝ)^4)^5 := by ring
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hk₀ _) hn _

theorem time_floor (C : Data d) (r : Path C) (hr : r.row≠none) :
    1/(2*(C.n:ℝ))≤t₀ C r := by
  rcases hrow : r.row with _|j
  · exact False.elim (hr hrow)
  · have hA : 1≤C.A := by have := C.hA; omega
    have hScheduled : ∀ z : ClockScheduledTableAddresses.Discrete C.p C.H,
        1/(2*(C.n:ℝ))≤ClockScheduledTableAddresses.time C.p C.H z :=
      (scheduled_count_and_floor (A:=C.A) (K:=C.k) (s:=C.s) hA C.k16 rfl).2
    have hClock : t₀ C r=ClockScheduledTableAddresses.time C.p C.H j :=
      congrArg (fun w : C.Idx=>w.elim r.start.val (ClockScheduledTableAddresses.time C.p C.H)) hrow
    rw [hClock]
    exact hScheduled j

/-- The numerical angular absorption after the same-law Av transfer.
This uses the exact schedule floor, not a lower bound on arbitrary
continuous initial clock times. -/
theorem cutoff_angle (C : Data d) (r : Path C) (hr : r.row≠none) :
    let τ := t₀ C r
    (cutoffConstant C.L+1)*|coefficient C r|≤C.q^2*τ := by
  intro τ
  let n : ℝ := C.n
  have hn₂ : 2≤n := by
    have ha : C.A≠0 := by have := C.hA; omega
    have hb : C.k≤C.n :=
      (Nat.le_self_pow ha C.k).trans (Nat.le_self_pow (by decide : 4≠0) (C.k^C.A))
    have hnNat : (2:ℕ)≤C.n := ((by omega : 2≤16).trans C.k16).trans hb
    have hnReal : (2:ℝ)≤(C.n:ℝ) := by exact_mod_cast hnNat
    exact hnReal
  have hn₀ : 0<n := (by norm_num : (0:ℝ)<2).trans_le hn₂
  have hFloor : 1/(2*n)≤τ := time_floor C r hr
  have hT : n^5*C.q^2≤1/(2*n) := by
    have hpow : 2*n*n^5≤(n^C.k)^2 := calc
      _ = 2*n^6 := by ring
      _ ≤ n*n^6 := mul_le_mul_of_nonneg_right hn₂ (by positivity)
      _ = n^7 := by ring
      _ ≤ n^(C.k*2) := pow_le_pow_right₀ ((by norm_num : (1:ℝ)≤2).trans hn₂)
        (by have := C.k16; omega)
      _ = _ := pow_mul ..
    change n^5*((n^C.k)⁻¹)^2≤_
    rw [inv_pow,←div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [one_mul,mul_comm (n^5) (2*n)]
    exact hpow
  calc
    _ ≤ n^5*C.q^4 := mul_le_mul (cutoff_bound C) (coefficient_abs C r) (abs_nonneg _) (by positivity)
    _ = C.q^2*(n^5*C.q^2) := by ring
    _ ≤ C.q^2*(1/(2*n)) := mul_le_mul_of_nonneg_left hT (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hFloor (sq_nonneg _)

#assert_standard_axioms ColdStartV13.V0808GainChronologicalAngle.coefficient_abs
#assert_standard_axioms ColdStartV13.V0808GainChronologicalAngle.time_floor
#assert_standard_axioms ColdStartV13.V0808GainChronologicalAngle.cutoff_angle
end
end ColdStartV13.V0808GainChronologicalAngle
