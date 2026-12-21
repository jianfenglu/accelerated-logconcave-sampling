import ColdStartV13.ImplicitRowSelectedControls

/-!
# The scalar budget of an actual affine-selected ordered tensor

Every selected child contributes its coefficient cap; the unique
tested slot contributes the squared energy of its true route.
A normalized affine child has ordinary cap one, and its test
uses the neighboring force energy at the actually pushed vector.
-/

namespace ColdStartV13.ImplicitRowGeometricStar

open Finset ColdStartV13.GaussianSobolev
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStars ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowAffineStars ColdStartV13.ImplicitRowAffineExpansion
open ColdStartV13.ImplicitRowSelectedControls

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared tested energy for one exact selected composition on its
original root and concatenated input slots. -/
def routedEnergy (l : List ℕ) (ch : ChildTensors l ι) (flags : AffineFlags l)
    (G : (PUnit.{1}⊕Fin l.length)→(ι→ℝ)→ℝ) (H : ChildGeometry l ι) :
    ExternalSlots l PUnit.{1}→(ι→ℝ)→ℝ :=
  renameGeometry (externalEquiv l PUnit.{1})
    (fun s w => match s with
      | .inl i => G (.inl i) w
      | .inr ⟨j,k⟩ => match flags j with
        | none => H j (.inl k) w
        | some e => G (.inr j) (affinePush e (ch j) w))

private theorem mul_otherChildren {n : ℕ} (q : Fin n→ℝ) (j : Fin n) :
    q j*otherChildren q j = ∏ k,q k := by
  unfold otherChildren
  rw [← prod_erase_mul (s:=univ) q (mem_univ j),mul_comm (q j)]
  apply congrArg (fun z : ℝ => z * q j)
  rw [← prod_ite_mem_eq (univ.erase j) q]
  apply prod_congr rfl
  intro k _
  by_cases h : k=j <;> simp [h]

omit [DecidableEq ι] in
/-- The closed formula for the tested geometry of the complete star.
The ordinary factor of the tested affine leaf is exactly one, while
its Hessian norm is evaluated after the actual leaf map. -/
theorem mixedStarGeometry_factor (l : List ℕ)
    (p : ℝ) (q : Fin l.length→ℝ) (ch : ChildTensors l ι) (flags : AffineFlags l)
    (G : (PUnit.{1}⊕Fin l.length)→(ι→ℝ)→ℝ) (H : ChildGeometry l ι)
    (hq : ∀ j, (flags j).isSome → q j = 1)
    (s : ExternalSlots l PUnit.{1}) (w : ι→ℝ) :
    mixedStarGeometry l PUnit.{1} p q ch flags (fun i v=>p*Real.sqrt (G i v))
      (fun j i v=>q j*Real.sqrt (H j i v)) s w =
      (p*∏ j,q j)*Real.sqrt (routedEnergy l ch flags G H s w) := by
  obtain ⟨s,rfl⟩ := (externalEquiv l PUnit.{1}).surjective s
  rcases s with i|⟨j,i⟩
  · rw [externalEquiv_root,mixedStarGeometry_root,← externalEquiv_root]
    simp only [routedEnergy,renameGeometry,Equiv.symm_apply_apply]
    ring
  · rw [externalEquiv_child,mixedStarGeometry_child,← externalEquiv_child]
    simp only [routedEnergy,renameGeometry,Equiv.symm_apply_apply]
    have hM := mul_otherChildren q j
    cases he : flags j with
    | none =>
      simp only
      rw [← hM]
      ring
    | some e =>
      have hj := hq j (by rw [he]; rfl)
      rw [hj,one_mul] at hM
      rw [← hM]
      ring

/-- Actual selected leading-term tensor factored as the scalar
product times the routed Hessian test. There is no loss from routing
an affine slot into the neighbor. -/
theorem selectedTensor_geometric_controls {n : ℕ} (c : Composition n)
    (q u d : FormalMultilinearSeries ℝ (V ι) (V ι))
    (β : Fin c.length→Bool) (flags : AffineFlags c.blocks)
    {a : ℝ} {b : Fin c.length→ℝ}
    (Q : (PUnit.{1}⊕Fin c.length)→(ι→ℝ)→ℝ) (R : ChildGeometry c.blocks ι)
    (ha : 0≤a) (hb : ∀ j,0≤b j) (hba : ∀ j, (flags j).isSome → b j = 1)
    (hQ : allSplits (rootCoeff c.blocks (q c.length)) a)
    (hQt : allTests (rootCoeff c.blocks (q c.length)) (fun i v=>Real.sqrt (Q i v)) a)
    (hP : ∀ j, allSplits (childCoeff c.blocks (selectedChild c u d β) j) (b j))
    (hPt : ∀ j, flags j = none →
      allTests (childCoeff c.blocks (selectedChild c u d β) j) (fun i v=>Real.sqrt (R j i v)) (b j)) :
    allSplits (selectedTensor c q u d β) (a*∏ j,b j) ∧
      allTests (selectedTensor c q u d β)
        (fun s w => Real.sqrt (routedEnergy c.blocks (childCoeff c.blocks (selectedChild c u d β))
          flags Q R ((compositionExterior c).symm s) w))
        (a*∏ j,b j) := by
  have ht := selectedTensor_controls c q u d β flags ha hb hQ
    (G:=fun i v=>a*Real.sqrt (Q i v)) (H:=fun j i v=>b j*Real.sqrt (R j i v))
    (fun i v=>by simpa only [one_mul] using hQt i v) hP
    (fun j hj i v=>by simpa only [one_mul] using hPt j hj i v)
  refine ⟨ht.1,fun s w=>?_⟩
  have hs := ht.2 s w
  rw [one_mul] at hs
  refine hs.trans_eq ?_
  exact mixedStarGeometry_factor c.blocks a b _ flags Q R hba _ _

end
end ColdStartV13.ImplicitRowGeometricStar
