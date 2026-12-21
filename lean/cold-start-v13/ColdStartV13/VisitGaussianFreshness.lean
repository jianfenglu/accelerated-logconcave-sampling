import ColdStartV13.VisitFiniteGaussianLaw
import ColdStartV13.VisitProjectionKernel

/-!
# Freshness relative to disjoint portions of the actual finite cylinder

A state constructed as a measurable function of past indices is
independent of any disjoint future group. In particular the independent
standard full base array is independent of the two sampled-length
normals. This is a finite-address product statement, not a TV claim.
-/

namespace ColdStartV13.VisitGaussianFreshness

open MeasureTheory ProbabilityTheory VisitGaussianSupply VisitArrayConditioning
open VisitFiniteGaussianLaw VisitScheduledDriver VisitOuterArithmetic VisitController
open Finset

noncomputable section

theorem addressGroups_indep {d : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    (a : I → Address d) (b : J → Address d) (h : ∀ i j, a i ≠ b j) :
    IndepFun (fun (ω : Realization d) (i : I) => ω (a i))
      (fun (ω : Realization d) (j : J) => ω (b j)) (baseMeasure d) := by
  classical
  let A := Finset.univ.image a
  let B := Finset.univ.image b
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro k ha hb
    obtain ⟨i,_,hai⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,hbj⟩ := Finset.mem_image.mp hb
    exact h i j (hai.trans hbj.symm)
  have hIndep := (coordinates_independent d).indepFun_finset A B hAB
    (fun i => measurable_pi_apply i)
  let ra : (↑A → ℝ) → I → ℝ := fun f i => f ⟨a i,Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
  let rb : (↑B → ℝ) → J → ℝ := fun f j => f ⟨b j,Finset.mem_image_of_mem b (Finset.mem_univ _)⟩
  have hma : Measurable ra := measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  have hmb : Measurable rb := measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  exact hIndep.comp hma hmb

theorem addressGroups_after_maps {d : ℕ} {I J U V : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace U] [MeasurableSpace V] (a : I → Address d) (b : J → Address d)
    (h : ∀ i j, a i ≠ b j) (f : (I → ℝ) → U) (g : (J → ℝ) → V)
    (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun ω : Realization d => f (fun i => ω (a i)))
      (fun ω : Realization d => g (fun j => ω (b j))) (baseMeasure d) :=
  (addressGroups_indep a b h).comp hf hg

theorem physicalLength_base_indep {d : ℕ} (p t m : ℕ) :
    IndepFun (fun ω : Realization d =>
      sampleLength (1/16) ((source ω).step p t).g₁ ((source ω).step p t).g₂)
      (indexedArray (d:=d) p t m) (baseMeasure d) := by
  let a : Fin 2 → Address d := fun i => .inl (t,i)
  let b : Fin m × Fin d → Address d := fun i => .inr (⟨p,.physicalBase t i.1.val⟩,i.2)
  let f : (Fin 2 → ℝ) → ℝ := fun x => sampleLength (1/16) (x 0) (x 1)
  let g : (Fin m × Fin d → ℝ) → ArraySpace m d := WithLp.toLp 2
  have hf : Measurable f := by
    unfold f sampleLength
    fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  exact addressGroups_after_maps a b (by intro i j; simp [a,b]) f g hf hg

/-- Arbitrary measurable products of two disjoint selections from the
complete finite cylinder remain independent. This can use actual
time/role labels rather than postulating an extra source. -/
theorem fullCylinder_groups_indep {p d N : ℕ} {q L : ℝ} {k : ℕ} {I J U V : Type*}
    [Fintype I] [Fintype J] [MeasurableSpace U] [MeasurableSpace V]
    (a : I → FullScalarSlot p d N q L k) (b : J → FullScalarSlot p d N q L k)
    (h : ∀ i j, a i ≠ b j) (f : (I → ℝ) → U) (g : (J → ℝ) → V)
    (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun ω : Realization d => f (fun i => ω (fullAddress (a i))))
      (fun ω : Realization d => g (fun j => ω (fullAddress (b j)))) (baseMeasure d) := by
  exact addressGroups_after_maps _ _
    (fun i j hj => h i j (fullAddress_injective hj)) f g hf hg

end
end ColdStartV13.VisitGaussianFreshness
