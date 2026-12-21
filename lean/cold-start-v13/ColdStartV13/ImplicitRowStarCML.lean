import ColdStartV13.ImplicitRowStars
import ColdStartV13.GaussianSobolev
import Mathlib.Analysis.Analytic.Composition

/-!
# Exact connection from a Fréchet chain-rule composition to its tree

The chain-rule term is expanded in the existing orthonormal coordinate
basis. Its exterior labels consist of the force output and the ordered
input slots of the composition. The tree bounds therefore apply to
the actual analytic coefficient term.
-/

namespace ColdStartV13.ImplicitRowStarCML

open Finset ColdStartV13.GaussianSobolev
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStars

noncomputable section
universe u
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem basisDir_sum (v : V ι) : (∑ j, (v j) • basisDir j) = v := by
  apply PiLp.ext
  intro j
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) j) (∑ i, v i • basisDir i) = v j
  rw [map_sum,sum_eq_single j]
  · simp [basisDir,EuclideanSpace.single]
  · intro i _ hi
    simp [basisDir,EuclideanSpace.single,Ne.symm hi]
  · simp

/-- The root coefficient tensor pairs its vector output with the
distinguished output coordinate. -/
def rootCoeff (l : List ℕ) (q : V ι [×l.length]→L[ℝ] V ι) :
    Tensor (PUnit.{1}⊕Fin l.length) ι :=
  fun v => q (fun j => basisDir (v (.inr j))) (v (.inl PUnit.unit))

/-- Child tensors have one output on their shared edge and the
prescribed ordered exterior input slots. -/
def childCoeff (l : List ℕ) (p : ∀ j : Fin l.length, V ι [×(l.get j)]→L[ℝ] V ι) :
    ChildTensors l ι :=
  fun j v => p j (fun i => basisDir (v (.inl i))) (v (.inr PUnit.unit))

/-- Orthogonal expansion of the complete vector-valued star of the
actual multilinear coefficients. No tensor identity is posited. -/
theorem star_coeffMultilinear (l : List ℕ) (q : V ι [×l.length]→L[ℝ] V ι)
    (p : ∀ j : Fin l.length, V ι [×(l.get j)]→L[ℝ] V ι)
    (z : ExternalSlots l PUnit.{1}→ι) :
    star l PUnit.{1} (rootCoeff l q) (childCoeff l p) z =
      (q fun j => p j (fun k=>basisDir (z (childSlot l PUnit.{1} j k))))
        (z (rootSlot l PUnit.{1} PUnit.unit)) := by
  let v (j : Fin l.length) := p j (fun k=>basisDir (z (childSlot l PUnit.{1} j k)))
  let o := z (rootSlot l PUnit.{1} PUnit.unit)
  let π := PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) o
  have hq : q v = ∑ r : Fin l.length→ι, (∏ j, (v j) (r j)) • q (fun j=>basisDir (r j)) := by
    calc
      q v = q (fun j => ∑ k, (v j) k • basisDir k) := by simp_rw [basisDir_sum]
      _ = ∑ r : Fin l.length→ι, q (fun j=> (v j) (r j) • basisDir (r j)) :=
        q.map_sum (fun j k => (v j) k • basisDir k)
      _ = _ := by simp_rw [ContinuousMultilinearMap.map_smul_univ]
  have hpq := congrArg π hq
  rw [map_sum] at hpq
  change _ = π (q v)
  rw [star_eq_sum, hpq]
  apply sum_congr rfl
  intro r _
  change (q (fun j => basisDir (r j))) o * (∏ j, (v j) (r j)) =
    π ((∏ j,(v j) (r j)) • q (fun j=>basisDir (r j)))
  rw [map_smul]
  exact mul_comm _ _

private def sigmaCons (n : ℕ) (l : List ℕ) :
    (Σ j : Fin (n::l).length, Fin ((n::l).get j)) ≃ Fin n ⊕ (Σ j : Fin l.length, Fin (l.get j)) where
  toFun u := Fin.cases (fun k => .inl k) (fun j k => .inr ⟨j,k⟩) u.1 u.2
  invFun
    | .inl k => ⟨0,k⟩
    | .inr ⟨j,k⟩ => ⟨j.succ,k⟩
  left_inv u := by obtain ⟨j,k⟩ := u; cases j using Fin.cases <;> rfl
  right_inv u := by rcases u with k|⟨j,k⟩ <;> rfl

/-- The exact externally visible slot labels, independent of the
order in which contractions were performed. -/
def externalEquiv (l : List ℕ) (R : Type u) :
    R⊕(Σ j : Fin l.length, Fin (l.get j)) ≃ ExternalSlots l R :=
  match l with
  | [] =>
    letI : IsEmpty (Σ j : Fin ([] : List ℕ).length, Fin (([] : List ℕ).get j)) :=
      ⟨fun j => Fin.elim0 j.1⟩
    Equiv.sumEmpty _ _
  | n::l => (Equiv.sumCongr (Equiv.refl R) (sigmaCons n l)).trans
    ((Equiv.sumAssoc R (Fin n) (Σ j : Fin l.length, Fin (l.get j))).symm.trans
      (externalEquiv l (R⊕Fin n)))

@[simp] theorem externalEquiv_root (l : List ℕ) (R : Type u) (r : R) :
    externalEquiv l R (.inl r) = rootSlot l R r := by
  induction l generalizing R with
  | nil => rfl
  | cons n l ih => exact ih (R⊕Fin n) (.inl r)

@[simp] theorem externalEquiv_child (l : List ℕ) (R : Type u) (j : Fin l.length) (i : Fin (l.get j)) :
    externalEquiv l R (.inr ⟨j,i⟩) = childSlot l R j i := by
  induction l generalizing R with
  | nil => exact Fin.elim0 j
  | cons n l ih =>
    cases j using Fin.cases
    · exact externalEquiv_root l (R⊕Fin n) (.inr i)
    · next j => exact ih (R⊕Fin n) j i

/-- Relabel the tree exterior by the single force output and the
actual global input positions of the ordered composition. -/
def compositionExterior {n : ℕ} (c : Composition n) :
    ExternalSlots c.blocks PUnit.{1} ≃ PUnit.{1}⊕Fin n :=
  (externalEquiv c.blocks PUnit.{1}).symm.trans (Equiv.sumCongr (Equiv.refl _) c.blocksFinEquiv)

/-- Coordinates of the actual nonsymmetrized Fréchet subterm. -/
def coeffTensor {n : ℕ} (t : V ι [×n]→L[ℝ] V ι) : Tensor (PUnit.{1}⊕Fin n) ι :=
  fun v => (t fun j => basisDir (v (.inr j))) (v (.inl PUnit.unit))

/-- The star bound applies to the actual object in
`FormalMultilinearSeries.compAlongComposition`. -/
theorem star_eq_compAlongComposition {n : ℕ} (c : Composition n)
    (q p : FormalMultilinearSeries ℝ (V ι) (V ι)) :
    rename (compositionExterior c)
        (star c.blocks PUnit.{1} (rootCoeff c.blocks (q c.length))
          (childCoeff c.blocks (fun j => p (c.blocksFun j)))) =
      coeffTensor (q.compAlongComposition p c) := by
  funext v
  unfold rename coeffTensor
  let Q : V ι [×c.blocks.length]→L[ℝ] V ι := q c.blocks.length
  let P : ∀ j : Fin c.blocks.length, V ι [×(c.blocks.get j)]→L[ℝ] V ι :=
    fun j => p (c.blocks.get j)
  let z := v ∘ compositionExterior c
  change star c.blocks PUnit.{1} (rootCoeff c.blocks Q) (childCoeff c.blocks P) z = _
  rw [star_coeffMultilinear c.blocks Q P z]
  change _ = (q c.length (p.applyComposition c (fun j=>basisDir (v (.inr j))))) (v (.inl PUnit.unit))
  unfold FormalMultilinearSeries.applyComposition
  have ho : (compositionExterior c (rootSlot c.blocks PUnit.{1} PUnit.unit)) = .inl PUnit.unit := by
    unfold compositionExterior
    rw [Equiv.trans_apply]
    have he := congrArg (externalEquiv c.blocks PUnit.{1}).symm
      (externalEquiv_root c.blocks PUnit.{1} PUnit.unit)
    rw [Equiv.symm_apply_apply] at he
    rw [← he]
    rfl
  have hI (j : Fin c.blocks.length) (k : Fin (c.blocks.get j)) :
      compositionExterior c (childSlot c.blocks PUnit.{1} j k) = .inr (c.embedding j k) := by
    unfold compositionExterior
    rw [Equiv.trans_apply]
    have he := congrArg (externalEquiv c.blocks PUnit.{1}).symm
      (externalEquiv_child c.blocks PUnit.{1} j k)
    rw [Equiv.symm_apply_apply] at he
    rw [← he]
    rfl
  simp only [z,Q,P,Function.comp_apply,ho,hI]
  rfl




omit [DecidableEq ι] in
private theorem changeSplitInstance {S : Type*} {f f' : Fintype S}
    {t : Tensor S ι} {c : ℝ} (h : @allSplits S ι f _ t c) :
    @allSplits S ι f' _ t c := by
  have he : f=f' := Subsingleton.elim _ _
  subst f'; exact h

omit [DecidableEq ι] in
private theorem changeTestInstance {S : Type*} {f f' : Fintype S}
    {t : Tensor S ι} {G : S→(ι→ℝ)→ℝ} {c : ℝ} (h : @allTests S ι f _ t G c) :
    @allTests S ι f' _ t G c := by
  have he : f=f' := Subsingleton.elim _ _
  subst f'; exact h

/-- Both the ordinary split component and each individual anisotropic
test of the actual analytic composition term are transmitted from the
factors with exactly the geometric star allowance. -/
theorem compAlongComposition_controls {n : ℕ} (c : Composition n)
    (q p : FormalMultilinearSeries ℝ (V ι) (V ι))
    {a : ℝ} {b : Fin c.length→ℝ}
    {G : (PUnit.{1}⊕Fin c.length)→(ι→ℝ)→ℝ} {H : ChildGeometry c.blocks ι}
    (ha : 0≤a) (hb : ∀ j,0≤b j)
    (hQ : allSplits (rootCoeff c.blocks (q c.length)) a)
    (hQt : allTests (rootCoeff c.blocks (q c.length)) G 1)
    (hP : ∀ j, allSplits (childCoeff c.blocks (fun k=>p (c.blocksFun k)) j) (b j))
    (hPt : ∀ j, allTests (childCoeff c.blocks (fun k=>p (c.blocksFun k)) j) (H j) 1) :
    allSplits (coeffTensor (q.compAlongComposition p c)) (a*∏ j,b j) ∧
      allTests (coeffTensor (q.compAlongComposition p c))
        (renameGeometry (compositionExterior c) (starGeometry c.blocks PUnit.{1} a b G H)) 1 := by
  have hl (j : Fin c.blocks.length) : 0<c.blocks.get j :=
    c.blocks_pos (List.get_mem _ _)
  have h := star_controls c.blocks PUnit.{1} hl ha hb hQ hQt hP hPt
  rw [← star_eq_compAlongComposition]
  let hF : Fintype (ExternalSlots c.blocks PUnit.{1}) :=
    Fintype.ofEquiv (PUnit.{1}⊕Fin n) (compositionExterior c).symm
  exact ⟨allSplits_rename (compositionExterior c) (changeSplitInstance h.1),
    allTests_rename (compositionExterior c) (changeTestInstance h.2)⟩

end
end ColdStartV13.ImplicitRowStarCML
