import ColdStartV13.CumulantMajorant
import Mathlib.Tactic.Ring

/-!
# Dimension-free one-edge contraction, Appendix A

Each contraction is a matrix composition tensored with the identities
on unaffected slots.  The split and tested-Hilbert–Schmidt estimates
are kept separate.  The result is algebra over finite orthonormal
coordinates and uses no bound on the size of the coordinate sets.
-/

namespace ColdStartV13.ImplicitRowContractions

open Finset ColdStartV13.CumulantMajorant

noncomputable section

variable {I J K L S T : Type*} [Fintype I] [Fintype J] [Fintype K]
  [Fintype L] [Fintype S] [Fintype T]

/-- Matrix multiplication in coordinate form. -/
def mm (A : I → S → ℝ) (B : S → J → ℝ) (i : I) (j : J) : ℝ :=
  ∑ s, A i s * B s j

omit [Fintype I] in
theorem action_mm (A : I → S → ℝ) (B : S → J → ℝ) (x : J → ℝ) :
    action (mm A B) x = action A (action B x) := by
  funext i
  unfold action mm
  simp_rw [Finset.sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem splitBound_mm {A : I → S → ℝ} {B : S → J → ℝ} {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hA : splitBound A a) (hB : splitBound B b) :
    splitBound (mm A B) (a*b) := by
  apply splitBound_of_energyBound (mul_nonneg ha hb)
  intro x
  rw [action_mm,mul_pow]
  exact (energyBound_of_splitBound ha hA (action B x)).trans
    ((mul_le_mul_of_nonneg_left (energyBound_of_splitBound hb hB x) (sq_nonneg _)).trans_eq (by ring))

/-- Identity on any finite untouched coordinate block. -/
def delta [DecidableEq I] (i j : I) : ℝ := if i=j then 1 else 0

theorem splitBound_delta [DecidableEq I] : splitBound (delta : I → I → ℝ) 1 := by
  apply splitBound_of_energyBound zero_le_one
  intro x
  have he : action (delta : I → I → ℝ) x = x := by
    funext i
    simp [action,delta]
  simp [he]

/-- One-edge contraction in a fixed outside split: `I×K` on the left
and `J×L` on the right. The edge points from B into A. -/
def join (A : I → J × S → ℝ) (B : S × K → L → ℝ) (ik : I×K) (jl : J×L) : ℝ :=
  ∑ s, A ik.1 (jl.1,s) * B (s,ik.2) jl.2

/-- The exact source one-edge split norm product, including untouched
left and right slots, with no dimension loss. -/
theorem splitBound_join [DecidableEq J] [DecidableEq K]
    {A : I → J × S → ℝ} {B : S × K → L → ℝ} {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hA : splitBound A a) (hB : splitBound B b) :
    splitBound (join A B) (a*b) := by
  let A' := kron A (delta : K→K→ℝ)
  let B' := kron (delta : J→J→ℝ) B
  let e : J × (S × K) ≃ (J × S) × K := (Equiv.prodAssoc J S K).symm
  have hA' : splitBound A' a := by
    simpa only [mul_one] using splitBound_kron ha zero_le_one hA (splitBound_delta (I:=K))
  have hB' : splitBound B' b := by
    simpa only [one_mul] using splitBound_kron zero_le_one hb (splitBound_delta (I:=J)) hB
  have h := splitBound_mm ha hb (splitBound_reindex hA' (Equiv.refl _) e) hB'
  have he : mm (fun i j => A' ((Equiv.refl _) i) (e j)) B' = join A B := by
    funext i j
    unfold mm join A' B'
    rw [Fintype.sum_prod_type]
    simp only [Equiv.refl_apply, kron, e, Equiv.prodAssoc_symm_apply]
    simp_rw [delta]
    have hj (p : J) (q : S × K) :
        A i.1 (p,q.1) * (if i.2=q.2 then 1 else 0) *
          ((if p=j.1 then 1 else 0) * B (q.1,q.2) j.2) =
        if p=j.1 then (if i.2=q.2 then A i.1 (p,q.1) * B (q.1,q.2) j.2 else 0) else 0 := by
      split <;> split <;> simp_all
    simp_rw [hj, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Fintype.sum_prod_type]
    simp
  rwa [he] at h

/-- An arbitrary Hilbert–Schmidt tensor can be the factor in which a
slot has already been tested. Applying the other factor along the
joining coordinate multiplies the Hilbert–Schmidt norm by at most the
split operator bound; there is no trace or dimension loss. -/
theorem tested_hs_join {A : I → S → ℝ} {a : ℝ}
    (ha : 0≤a) (hA : splitBound A a) (t : S × T → ℝ) :
    Real.sqrt (energy (fun ik : I×T => ∑ s, A ik.1 s * t (s,ik.2))) ≤
      a * Real.sqrt (energy t) := by
  have hp : energy (fun ik : I×T => ∑ s, A ik.1 s * t (s,ik.2)) ≤ a^2 * energy t := by
    unfold energy
    rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type_right,mul_sum]
    apply sum_le_sum
    intro k _
    exact energyBound_of_splitBound ha hA (fun s => t (s,k))
  exact (Real.sqrt_le_sqrt hp).trans_eq (by rw [Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha])


/-- The exact row Cauchy--Schwarz estimate used in Appendix A to combine
different local Hessian tests into the common output row Hessian. -/
theorem weighted_test_sqrt {w q : I → ℝ} {C Q : ℝ}
    (hw : ∀ i, 0≤w i) (hq : ∀ i, 0≤q i) (hC : 0≤C) (_hQ : 0≤Q)
    (hW : ∑ i, w i ≤ C) (hH : ∑ i, w i*q i ≤ C*Q) :
    (∑ i, w i * Real.sqrt (q i)) ≤ C * Real.sqrt Q := by
  have hs := sum_mul_sq_le_sq_mul_sq (univ : Finset I)
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * Real.sqrt (q i))
  have he (i : I) : Real.sqrt (w i)*(Real.sqrt (w i)*Real.sqrt (q i)) =
      w i * Real.sqrt (q i) := by
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hw i)]
  have he2 (i : I) : (Real.sqrt (w i)*Real.sqrt (q i))^2 = w i*q i := by
    rw [mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hq i)]
  simp_rw [he,he2,Real.sq_sqrt (hw _)] at hs
  have hsum : 0≤∑ i, w i * Real.sqrt (q i) := sum_nonneg fun i _ =>
    mul_nonneg (hw i) (Real.sqrt_nonneg _)
  have hprod : (∑ i, w i) * (∑ i, w i*q i) ≤ C^2 * Q := by
    calc
      _ ≤ C * (C*Q) := mul_le_mul hW hH
        (sum_nonneg fun i _ => mul_nonneg (hw i) (hq i)) hC
      _ = _ := by ring
  have hh := Real.sqrt_le_sqrt (hs.trans hprod)
  rwa [Real.sqrt_sq hsum, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC] at hh

/-- An affine scalar block read with Euclidean coefficient vector of
norm at most one contracts every Hessian Gram norm, without requiring
the Hessians of different rows to commute. -/
theorem scalar_block_gram_contraction {a : J → ℝ} (ha : energy a ≤ 1)
    (u : J × K → ℝ) :
    energy (fun k => ∑ j, a j*u (j,k)) ≤ energy u := by
  unfold energy
  rw [Fintype.sum_prod_type_right]
  apply sum_le_sum
  intro k _
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset J) a (fun j => u (j,k))
  exact h.trans ((mul_le_mul_of_nonneg_right ha (sum_nonneg fun j _ => sq_nonneg (u (j,k)))).trans_eq (one_mul _))

/-- The tested HS row norm bound after an affine scalar block read.
The `u i` arrays are Gram coordinates of each local Hessian evaluated
on every input block. Row bounds on their summed energies give exactly
the manuscript `L₀ |v|_H` tested inner contribution. -/
theorem tested_affine_row {w : I → ℝ} {a : I → J → ℝ} {C Q : ℝ}
    (hw : ∀ i, 0≤w i) (ha : ∀ i, energy (a i) ≤ 1) (hC : 0≤C) (hQ : 0≤Q)
    (u : I → J × K → ℝ)
    (hW : ∑ i, w i ≤ C) (hH : ∑ i, w i * energy (u i) ≤ C*Q) :
    (∑ i, w i * Real.sqrt (energy (fun k => ∑ j, a i j*u i (j,k)))) ≤
      C * Real.sqrt Q := by
  apply weighted_test_sqrt hw (fun _ => energy_nonneg _) hC hQ hW
  exact (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (scalar_block_gram_contraction (ha i) (u i)) (hw i))).trans hH

end
end ColdStartV13.ImplicitRowContractions
