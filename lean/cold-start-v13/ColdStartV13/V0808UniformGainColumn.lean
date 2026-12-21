import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitCoefficientPhysicalPath

/-! The auxiliary path of §6.3 scales all local nonroot coefficients
together, leaves the root coefficient equal to the sampled length,
and uses exactly the physical compensated spare. -/
namespace ColdStartV13.V0808UniformGainColumn
open Set Filter Finset
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath
open scoped Topology BigOperators
noncomputable section

def scaledReduction {p H : ℕ} (ζ : Reduction p H) (u : Icc (0:ℝ) 1) : Reduction p H :=
  fun j=>⟨(u:ℝ)*(ζ j:ℝ),mul_nonneg u.2.1 (ζ j).2.1,
    (mul_le_mul_of_nonneg_right u.2.2 (ζ j).2.1).trans (by simpa using (ζ j).2.2)⟩

def uniformDirection {p H : ℕ} (ζ : Reduction p H) (s : ℝ) : Fin (Total p H)→ℝ :=
  Fin.cases 0 (Fin.addCases (fun j=>s*reduced p H ζ j) (fun _=>0))

def uniformRetained {p H : ℕ} (ζ : Reduction p H) (s u : ℝ) : Fin (Total p H)→ℝ :=
  Fin.cases s (fun j=>u*uniformDirection ζ s j.succ)

theorem literal {p H : ℕ} (ζ : Reduction p H) (s : ℝ) (u : Icc (0:ℝ) 1) :
    uniformRetained ζ s u=retained p H (scaledReduction ζ u) s := by
  funext i
  refine Fin.cases ?_ (fun k=>?_) i
  · simp [uniformRetained,retained,bare]
  · refine Fin.addCases (fun l=>?_) (fun l=>?_) k
    · simp only [uniformRetained,uniformDirection,retained,bare,scaledReduction,reduced,
        Fin.cases_succ,Fin.addCases_left]
      ring
    · simp only [uniformRetained,uniformDirection,retained,bare,Fin.cases_succ,
        Fin.addCases_right,mul_zero]

theorem direction_mass {p H : ℕ} (hp : 1≤p) (ζ : Reduction p H) (s : ℝ) :
    mass (uniformDirection ζ s)≤s^2 := by
  have h := bare_mass hp ζ
  change (∑ j,(bare p H ζ j)^2)≤2 at h
  rw [bare_sq] at h
  have h₁ : (∑ j,(reduced p H ζ j)^2)≤1 := by linarith
  unfold mass uniformDirection
  rw [Fin.sum_univ_succ,Fin.sum_univ_add]
  simp only [Fin.cases_zero,Fin.cases_succ,Fin.addCases_left,Fin.addCases_right,
    zero_pow (by decide : (2:ℕ)≠0),sum_const_zero,zero_add,add_zero,mul_pow,← mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg s) h₁

/-- Uniform auxiliary gain, with the original nonzero root and fixed
length. The norm bound charges the physical length exactly once, and
the derivative includes the original compensated spare. -/
theorem actual {p H : ℕ} (hp : 1≤p) (ζ : Reduction p H) {s β : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hβ : 1/2≤β^2) (u : Icc (0:ℝ) 1) :
    let a := uniformRetained ζ s u
    let b := uniformDirection ζ s
    let m := full β a
    let dm := tangent β a b
    a=retained p H (scaledReduction ζ u) s ∧
      mass m=β^2 ∧ mass dm≤2*s^2 ∧ dot m dm=0 ∧
      ∀i,HasDerivAt (fun v=>full β (uniformRetained ζ s v) i) (dm i) u := by
  intro a b m dm
  have hLit : a=retained p H (scaledReduction ζ u) s := literal ζ s u
  have hbound : mass a≤1/128 := calc
    _ = mass (retained p H (scaledReduction ζ u) s) := by rw [hLit]
    _ ≤ s^2*2 := retained_mass hp _ s
    _ ≤ _ := by nlinarith [sq_nonneg (1/16-s),mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  have ha : mass a<β^2 := by linarith
  have hrad : 0<Real.sqrt (β^2-mass a) := Real.sqrt_pos.mpr (sub_pos.mpr ha)
  refine ⟨hLit,fixed_norm β a ha.le,(tangent_mass β a b (by linarith)).trans
    (mul_le_mul_of_nonneg_left (direction_mass hp ζ s) (by norm_num)),?_,?_⟩
  · change dot (full β a) (tangent β a b)=0
    unfold dot
    rw [Fin.sum_univ_castSucc]
    simp only [full,tangent,Fin.lastCases_castSucc,Fin.lastCases_last]
    change dot a b+Real.sqrt (β^2-mass a)*(-dot a b/Real.sqrt (β^2-mass a))=0
    rw [←mul_div_assoc,mul_comm (Real.sqrt (β^2-mass a)) (-dot a b),
      mul_div_cancel_right₀ _ hrad.ne',add_neg_cancel]
  · apply tangent_deriv b _ ha
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · change HasDerivAt (fun _ : ℝ=>s) 0 u
      exact hasDerivAt_const _ _
    · simp only [uniformRetained,Fin.cases_succ,b]
      simpa only [one_mul] using (hasDerivAt_id' (u:ℝ)).mul_const (uniformDirection ζ s j.succ)

#print axioms literal
#assert_standard_axioms ColdStartV13.V0808UniformGainColumn.literal
#print axioms direction_mass
#assert_standard_axioms ColdStartV13.V0808UniformGainColumn.direction_mass
#print axioms actual
#assert_standard_axioms ColdStartV13.V0808UniformGainColumn.actual
end
end ColdStartV13.V0808UniformGainColumn
