import ColdStartV13.GainAxisJacobianEnergy

/-! Read a genuine tested pure block of an all-block Fréchet tensor,
including the Gaussian force Hessian and third derivatives. -/
namespace ColdStartV13.GainForceScalarRead
open Finset InnerProductSpace
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowLinearSplit
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.GainAxisTestedRestriction
open ColdStartV13.GainAxisJacobianEnergy
open private hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots

noncomputable section

private abbrev Slots (n : ℕ) := PUnit.{1}⊕Fin n

private def freeSlots (n : ℕ) : Fin n ≃ {j : Slots n // j≠.inl PUnit.unit} where
  toFun j := ⟨.inr j,by simp⟩
  invFun
    | ⟨.inr j,_⟩ => j
    | ⟨.inl a,h⟩ => False.elim (h (congrArg Sum.inl (Subsingleton.elim a PUnit.unit)))
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j|j,h⟩
    · cases j; exact False.elim (h rfl)
    · rfl

/-- Contract the output and preserve the complete residual array in the
ordinary ordered-slot coordinate convention. -/
theorem tested_output_energy {ι : Type*} [Fintype ι] {n : ℕ}
    (T : Tensor (Slots n) ι) (v : ι→ℝ) {K : ℝ}
    (hT : allTests T (fun _ w=>Real.sqrt (energy w)) K) :
    Real.sqrt (energy (fun e : Fin n→ι => ∑ k,v k*T (Sum.elim (fun _=>k) e))) ≤
      K*Real.sqrt (energy v) := by
  classical
  let E : (Fin n→ι) ≃ ({j : Slots n // j≠.inl PUnit.unit}→ι) :=
    Equiv.arrowCongr (freeSlots n) (Equiv.refl ι)
  let f := testAt T (.inl PUnit.unit) v
  have hE (e : Fin n→ι) : f (E e)=∑ k,v k*T (Sum.elim (fun _=>k) e) := by
    unfold f testAt
    apply sum_congr rfl
    intro k _
    congr 1
    apply congrArg T
    funext j
    cases j with
    | inl a => cases a; simp
    | inr b => simp [E,Equiv.arrowCongr,freeSlots]
  have h := hT (.inl PUnit.unit) v
  change hsNorm f ≤ _ at h
  change Real.sqrt (energy (fun e => ∑ k,v k*T (Sum.elim (fun _=>k) e))) ≤ _
  rw [hsNorm,hsArray_eq_norm,← energy_reindex E f] at h
  rw [show f ∘ E = (fun e => ∑ k,v k*T (Sum.elim (fun _=>k) e)) from funext hE] at h
  exact h

universe u
variable {B ι : Type u} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]

/-- Padded output block o, all input slots in b. This is exact at every
order for the actual affine slice; no differential of the slice or
Hilbert norm loss is introduced. -/
theorem tested_scalar_affine_block_jets (F : V (B×ι)→V (B×ι)) {n : ℕ}
    (hF : ContDiff ℝ n F) (c : V (B×ι)) (o b : B) (w v : V ι) {K : ℝ}
    (hK : allTests (coeffTensor (iteratedFDeriv ℝ n F (c+includeBlock b w)))
      (fun _ z=>Real.sqrt (energy z)) K) :
    let q := fun z : V ι => inner ℝ v (projectBlock o (F (c+includeBlock b z)))
    Real.sqrt (energy fun e : Fin n→ι =>
      iteratedFDeriv ℝ n q w (fun j => basisDir (e j))) ≤ K*‖v‖ := by
  intro q
  let blocks : Slots n→B := Sum.elim (fun _=>o) (fun _=>b)
  let T := restrictSlots (coeffTensor (iteratedFDeriv ℝ n F (c+includeBlock b w))) blocks
  have hT := allTests_restrictSlots _ blocks hK
  have h := tested_output_energy T (fun j=>v j) hT
  let P := (innerSL ℝ v).comp (projectBlock o)
  let L := includeBlock (ι:=ι) b
  let G := fun x : V (B×ι)=> F (c+x)
  have hG : ContDiff ℝ n G := hF.comp (contDiff_const.add contDiff_id)
  have hDer (e : Fin n→ι) : iteratedFDeriv ℝ n q w (fun j=>basisDir (e j)) =
      ∑ k,v k*T (Sum.elim (fun _=>k) e) := by
    change iteratedFDeriv ℝ n (P ∘ (G ∘ L)) w (fun j=>basisDir (e j)) = _
    rw [P.iteratedFDeriv_comp_left (hG.comp L.contDiff).contDiffAt le_rfl,
      L.iteratedFDeriv_comp_right hG w le_rfl]
    dsimp only [G]
    rw [iteratedFDeriv_comp_add_left]
    change inner ℝ v (projectBlock o (iteratedFDeriv ℝ n F (c+L w)
      (fun j=>L (basisDir (e j))))) = _
    simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial,projectBlock_apply,
      T,restrictSlots,coeffTensor,blocks,Sum.elim_inl,Sum.elim_inr,L,includeBlock_basis,mul_comm]
  simp_rw [hDer]
  rw [← sqrt_energy_eq_norm v]
  exact h

end
end ColdStartV13.GainForceScalarRead
