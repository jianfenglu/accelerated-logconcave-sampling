import ColdStartV13.VisitSpareSource

namespace ColdStartV13.VisitReducedInitialRow
open VisitArrayConditioning VisitOuterArithmetic VisitProjectionWeights VisitGaussianDirection
noncomputable section

theorem actual_initial_coeff (p H : ℕ) (g₁ g₂ : ℝ) :
    actualDirection p H g₁ g₂ ⟨0, by unfold actualCount; omega⟩ =
      sampleLength (1/16) g₁ g₂ := by
  rfl

theorem actual_length_positive (g₁ g₂ : ℝ) :
    0 < sampleLength (1/16) g₁ g₂ := by
  unfold sampleLength
  positivity

theorem initial_row_mass_positive {n : ℕ} (η : Fin n → ℝ) (i₀ : Fin n)
    (g₁ g₂ : ℝ) (hinit : η i₀ = sampleLength (1/16) g₁ g₂) :
    0 < ∑ i, (η i)^2 := by
  have hi : 0 < (η i₀)^2 := by rw [hinit]; positivity [actual_length_positive g₁ g₂]
  exact hi.trans_le (Finset.single_le_sum (fun i _ => sq_nonneg (η i)) (Finset.mem_univ i₀))

/-- Source layout: initial Z, physical G rows, then newly included W rows.
The latter have zero coefficients; only the G entries receive reductions. -/
def paddedRows (p H nw : ℕ) (g₁ g₂ : ℝ) : List ℝ :=
  let s := sampleLength (1/16) g₁ g₂
  s :: ((physicalWeights p H).map fun a => s * a.2) ++ List.replicate nw 0

theorem padded_rows_mass (p H nw : ℕ) (hp : 1 ≤ p) (g₁ g₂ : ℝ) :
    ( (paddedRows p H nw g₁ g₂).map (fun w => w^2) ).sum ≤ 1/128 := by
  let s := sampleLength (1/16) g₁ g₂
  have hs := sampleLength_small g₁ g₂
  have hs2 : s^2 ≤ (1/16 : ℝ)^2 := by
    change 0 ≤ s ∧ s ≤ 1/16 at hs
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ (1/16 : ℝ) + s by linarith [hs.1])]
  have hw := physicalWeights_sq_le_one hp H
  simp only [squares] at hw
  simp only [paddedRows, List.map_cons, List.map_append, List.map_map, List.map_replicate,
    zero_pow (by decide : (2 : ℕ) ≠ 0), List.sum_cons, List.sum_append, List.sum_replicate,
    nsmul_zero, add_zero, Function.comp_def, mul_pow]
  change s^2 + ((physicalWeights p H).map fun a => s^2 * a.2^2).sum ≤ _
  rw [List.sum_map_mul_left]
  have hmul : s^2 * ((physicalWeights p H).map fun a => a.2^2).sum ≤ s^2 :=
    mul_le_of_le_one_right (sq_nonneg _) hw
  linarith

def paddedCoeff (p H nw : ℕ) (g₁ g₂ : ℝ) :
    Fin (paddedRows p H nw g₁ g₂).length → ℝ :=
  (paddedRows p H nw g₁ g₂).get

theorem paddedCoeff_mass (p H nw : ℕ) (hp : 1 ≤ p) (g₁ g₂ : ℝ) :
    ∑ i, (paddedCoeff p H nw g₁ g₂ i)^2 ≤ 1/128 := by
  have h := padded_rows_mass p H nw hp g₁ g₂
  conv at h => lhs; arg 1; arg 2; rw [← List.ofFn_get (paddedRows p H nw g₁ g₂)]
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_def, paddedCoeff] using h

theorem paddedCoeff_initial (p H nw : ℕ) (g₁ g₂ : ℝ) :
    paddedCoeff p H nw g₁ g₂ ⟨0, by simp [paddedRows]⟩ =
      sampleLength (1/16) g₁ g₂ := rfl

theorem padded_reduced_parameters (p H nw : ℕ) (hp : 1 ≤ p) (g₁ g₂ : ℝ)
    (ζ : Fin (paddedRows p H nw g₁ g₂).length → ℝ)
    (hζ₀ : ∀ i, 0≤ζ i) (hζ₁ : ∀ i, ζ i≤1)
    (hroot : ζ ⟨0, by simp [paddedRows]⟩ = 1) :
    let η := fun i => ζ i * paddedCoeff p H nw g₁ g₂ i
    let b := √(∑ i, (η i)^2)
    0 < b ∧ b^2 = ∑ i, (η i)^2 ∧ b^2 ≤ 1/128 := by
  intro η b
  let i₀ : Fin (paddedRows p H nw g₁ g₂).length := ⟨0, by simp [paddedRows]⟩
  have hroot' : ζ i₀ = 1 := hroot
  have hinit : η i₀ = sampleLength (1/16) g₁ g₂ := by
    change ζ i₀ * paddedCoeff p H nw g₁ g₂ i₀ = _
    rw [hroot', one_mul]
    exact paddedCoeff_initial p H nw g₁ g₂
  have hpos := initial_row_mass_positive η i₀ g₁ g₂ hinit
  have hsq : b^2 = ∑ i, (η i)^2 := Real.sq_sqrt hpos.le
  refine ⟨Real.sqrt_pos.2 hpos, hsq, ?_⟩
  rw [hsq]
  apply le_trans _ (paddedCoeff_mass p H nw hp g₁ g₂)
  apply Finset.sum_le_sum
  intro i _
  change (ζ i * paddedCoeff p H nw g₁ g₂ i)^2 ≤ _
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [mul_nonneg (hζ₀ i) (sub_nonneg.mpr (hζ₁ i))])

end
end ColdStartV13.VisitReducedInitialRow

