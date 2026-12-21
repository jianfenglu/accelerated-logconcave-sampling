import ColdStartV13.GainAxesJacobian
import ColdStartV13.GainAxisTestedMatrix
import ColdStartV13.GainAxisTestedRestriction

/-! The actual tested doubly-read Jacobian, in the coordinates used
by the inverse variation DM. -/
namespace ColdStartV13.GainAxisJacobianEnergy

open Finset ColdStartV13.CumulantMajorant ColdStartV13.GaussianSobolev
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.GainAxisTestedRestriction ColdStartV13.GainAxisTestedMatrix
open ColdStartV13.GainAxesJacobian
open private basisDir_sum from ColdStartV13.ImplicitRowStarCML
noncomputable section

universe u
variable {B ι : Type u} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]

theorem includeBlock_basis (b : B) (i : ι) :
    includeBlock b (basisDir i)=basisDir (b,i) := by
  apply PiLp.ext
  intro j
  obtain ⟨d,k⟩:=j
  by_cases h : d=b
  · subst d; simp [basisDir,EuclideanSpace.single,Prod.ext_iff]
  · simp [basisDir,EuclideanSpace.single,Prod.ext_iff,h]

def blockSlots (o p q : B) : PUnit.{1}⊕Fin 2→B :=
  Sum.elim (fun _=>o) ![p,q]

set_option maxHeartbeats 700000 in
/-- Fix the test z in the derivative of the actual Jacobian. Its
remaining path×output HS energy is controlled without an ambient
dimension factor. p is the W block and q is either x or W. -/
theorem jacobian_read_hs (f : V (B×ι)→V (B×ι)) (hf : ContDiff ℝ 2 f)
    (c : V (B×ι)) (o p q : B) (w z : V ι) {K : ℝ}
    (hK : allTests (restrictSlots (coeffTensor
      (iteratedFDeriv ℝ 2 f (c+includeBlock p w))) (blockSlots o p q))
      (fun _ v=>Real.sqrt (energy v)) K) :
    let J := fun u : V ι=>fderiv ℝ (fun v : V ι => f (c+includeBlock p u+includeBlock q v)) 0
    (∑ i,∑ l, ((fderiv ℝ J w (basisDir l) z) (o,i))^2) ≤ K^2*energy (fun k=>z k) := by
  intro J
  let T := restrictSlots (coeffTensor (iteratedFDeriv ℝ 2 f (c+includeBlock p w))) (blockSlots o p q)
  have h := fixed_second_input_energy T hK (fun k=>z k)
  have hRow (i l : ι) :
      (fderiv ℝ J w (basisDir l) z) (o,i) =
        ∑ k,z k*T (Sum.elim (fun _=>i) ![l,k]) := by
    have hJ := fderiv_read_jacobian f hf c (includeBlock p) (includeBlock q) w (basisDir l) z
    change fderiv ℝ J w (basisDir l) z = _ at hJ
    rw [hJ,iteratedFDeriv_two_apply]
    let L := (fderiv ℝ (fderiv ℝ f) (c+includeBlock p w)) (includeBlock p (basisDir l))
    let L' := (PiLp.proj (𝕜:=ℝ) 2 (fun _ : B×ι => ℝ) (o,i)).comp (L.comp (includeBlock q))
    change L' z = _
    nth_rw 1 [← basisDir_sum z]
    rw [map_sum]
    apply sum_congr rfl
    intro k _
    rw [map_smul,smul_eq_mul]
    congr 1
    unfold L' L T restrictSlots coeffTensor
    rw [iteratedFDeriv_two_apply]
    simp only [ContinuousLinearMap.comp_apply,PiLp.proj_apply,blockSlots,Sum.elim_inl,
      Sum.elim_inr,Matrix.cons_val_zero,Matrix.cons_val_one,includeBlock_basis]
  simp_rw [hRow]
  exact h

end
end ColdStartV13.GainAxisJacobianEnergy
