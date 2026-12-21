import ColdStartV13.GaussianSobolevGrowth

/-! All-order Gaussian Sobolev divergence estimate with exact finite-slot
reindexing; no Gaussian dimension factor in the commutator. -/
namespace ColdStartV13.ClockDivergenceSobolev
open MeasureTheory Finset
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem removeNth_succ_cons (n : ℕ) (a : ι) (b : Fin (n+1)→ι) (k : Fin (n+1)) :
    Fin.removeNth (α:=fun _ => ι) k.succ (Fin.cons (α:=fun _ => ι) a b) = Fin.cons a (Fin.removeNth k b) := by
  exact Fin.cons_comp_succ_succAbove a b k

/-- A deleted Gaussian derivative label becomes the row index; the
remaining derivative word retains its exact order. -/
theorem projections_eq_deleted (ρ : ℝ) (n : ℕ) (d : Fin (n+1)→ι)
    (U : ι→V ι→ℝ) :
    projectionTerms ρ (List.ofFn d) U =
      List.ofFn (fun k : Fin (n+1) => scaledDerivatives ρ (List.ofFn (Fin.removeNth k d)) (U (d k))) := by
  induction n with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [List.ofFn_zero,projectionTerms,List.map_nil]
  | succ n ih =>
    obtain ⟨⟨a,b⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+2) => ι)).surjective d
    change projectionTerms ρ (List.ofFn (Fin.cons (α:=fun _ => ι) a b)) U =
      List.ofFn (fun k => scaledDerivatives ρ (List.ofFn (Fin.removeNth k (Fin.cons (α:=fun _ => ι) a b)))
        (U (Fin.cons (α:=fun _ => ι) a b k)))
    rw [List.ofFn_cons,projectionTerms,ih,List.map_ofFn]
    conv_rhs => rw [List.ofFn_succ]
    simp only [Fin.removeNth_zero,Fin.tail_cons,Fin.cons_zero,Fin.cons_succ,
      removeNth_succ_cons,List.ofFn_cons,scaledDerivatives]
    rfl

omit [DecidableEq ι] in
/-- Reindex one projection with a finite insertion equivalence.
No trace or derivative coordinate is counted a second time. -/
theorem sum_deleted {n : ℕ} (k : Fin (n+1)) (f : ι→(Fin n→ι)→ℝ) :
    (∑ d : Fin (n+1)→ι, f (d k) (Fin.removeNth k d)) =
      ∑ i,∑ e : Fin n→ι, f i e := by
  calc
    _ = ∑ p : ι × (Fin n→ι), f p.1 p.2 :=
      Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => ι) k).symm _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type _

theorem integrated_projection_sum (ρ : ℝ) (n : ℕ) (U : ι→V ι→ℝ) :
    (∑ d : Fin (n+1)→ι, ((projectionTerms ρ (List.ofFn d) U).map
      (fun f => ∫ x, (f x)^2 ∂gaussian ι)).sum) =
      ((n+1 : ℕ) : ℝ)*∑ i,∑ d : Fin n→ι,
        ∫ x, (scaledDerivatives ρ (List.ofFn d) (U i) x)^2 ∂gaussian ι := by
  simp_rw [projections_eq_deleted, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  rw [sum_comm]
  calc
    _ = ∑ _k : Fin (n+1), ∑ i,∑ d : Fin n→ι,
        ∫ x, (scaledDerivatives ρ (List.ofFn d) (U i) x)^2 ∂gaussian ι := by
      apply sum_congr rfl
      intro k _
      exact sum_deleted k (fun i d => ∫ x, (scaledDerivatives ρ (List.ofFn d) (U i) x)^2 ∂gaussian ι)
    _ = _ := by simp

/-- Integrated squared energy of all ordered scaled derivatives of a scalar. -/
def scalarEnergy (ρ : ℝ) (n : ℕ) (f : V ι→ℝ) : ℝ :=
  ∑ d : Fin n→ι, ∫ x, (scaledDerivatives ρ (List.ofFn d) f x)^2 ∂gaussian ι

/-- Integrated squared energy with the Gaussian row index carried. -/
def rowEnergy (ρ : ℝ) (n : ℕ) (U : ι→V ι→ℝ) : ℝ :=
  ∑ j, scalarEnergy ρ n (U j)

theorem scalarEnergy_zero (ρ : ℝ) (f : V ι→ℝ) :
    scalarEnergy ρ 0 f = ∫ x, (f x)^2 ∂gaussian ι := by
  simp [scalarEnergy,scaledDerivatives]

theorem scalarEnergy_succ (ρ : ℝ) (n : ℕ) (f : V ι→ℝ) :
    scalarEnergy ρ (n+1) f =
      ∑ i, ∑ d : Fin n→ι,
        ∫ x, (ρ*partialD i (scaledDerivatives ρ (List.ofFn d) f) x)^2 ∂gaussian ι := by
  unfold scalarEnergy
  simp_rw [List.ofFn_succ,scaledDerivatives]
  exact sum_deleted 0 (fun i d => ∫ x, (ρ*partialD i
    (scaledDerivatives ρ (List.ofFn d) f) x)^2 ∂gaussian ι)

/-- All Gaussian derivatives of a divergence, summed before bounding.
The order n+1 correction costs exactly (n+1)² times the order-n
row energy, not the number of Gaussian coordinates. This is the
finite-array quantitative commutator needed for the pure clock. -/
theorem divergence_succ_energy (U : ι→V ι→ℝ)
    (hU : ∀ j, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (U j))
    {ρ : ℝ} (hρ : ρ^2≤1) (n : ℕ)
    (hG : ∀ (d : Fin (n+1)→ι) j, GrowthTwo (scaledDerivatives ρ (List.ofFn d) (U j)))
    (hPr : ∀ (d : Fin n→ι) j, PolyGrowth (scaledDerivatives ρ (List.ofFn d) (U j))) :
    scalarEnergy ρ (n+1) (fun x => ρ*divergence U x) ≤
      2*(rowEnergy ρ (n+1) U + rowEnergy ρ (n+2) U) +
        2*ρ^4*((n+1 : ℕ) : ℝ)^2*rowEnergy ρ n U := by
  have h (d : Fin (n+1)→ι) := iterated_divergence_row_energy U hU hρ (List.ofFn d) (hG d)
    (by
      rw [projections_eq_deleted]
      intro f hf
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
      exact hPr (Fin.removeNth i d) (d i))
  have h' := sum_le_sum (s:= (univ : Finset (Fin (n+1)→ι))) (fun d _ => h d)
  simp only [List.length_ofFn] at h'
  unfold scalarEnergy
  refine h'.trans_eq ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum, sum_add_distrib, integrated_projection_sum]
  have h₀ : (∑ d : Fin (n+1)→ι,∑ j,∫ z,(scaledDerivatives ρ (List.ofFn d) (U j) z)^2
       ∂gaussian ι) = rowEnergy ρ (n+1) U := sum_comm
  rw [h₀]
  have h₁ : (∑ d : Fin (n+1)→ι,∑ j,∑ k,∫ z,(ρ*partialD k
       (scaledDerivatives ρ (List.ofFn d) (U j)) z)^2 ∂gaussian ι) = rowEnergy ρ (n+2) U := by
    rw [sum_comm]
    unfold rowEnergy
    apply sum_congr rfl
    intro j _
    rw [scalarEnergy_succ,sum_comm]
  rw [h₁]
  change 2*(rowEnergy ρ (n+1) U+rowEnergy ρ (n+2) U) +
      2*ρ^4*((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)*rowEnergy ρ n U) = _
  ring

theorem divergence_zero_energy (U : ι→V ι→ℝ)
    (hU : ∀ j, ContDiff ℝ 2 (U j))
    {ρ : ℝ} (hρ : ρ^2≤1) (hG : ∀ j, GrowthTwo (U j)) :
    scalarEnergy ρ 0 (fun x => ρ*divergence U x) ≤ rowEnergy ρ 0 U+rowEnergy ρ 1 U := by
  rw [scalarEnergy_zero]
  have h := divergence_scaled_energy_le U hU hG hρ
  refine h.trans_eq ?_
  unfold rowEnergy
  simp_rw [scalarEnergy_zero,scalarEnergy_succ, List.ofFn_zero,scaledDerivatives]
  simp

end
end ColdStartV13.ClockDivergenceSobolev
#print axioms ColdStartV13.ClockDivergenceSobolev.integrated_projection_sum
#print axioms ColdStartV13.ClockDivergenceSobolev.divergence_succ_energy
#print axioms ColdStartV13.ClockDivergenceSobolev.divergence_zero_energy
