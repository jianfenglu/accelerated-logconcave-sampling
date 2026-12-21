import ColdStartV13.GainAxisTestedMatrix
import ColdStartV13.GainAxisJacobianEnergy

/-! The complementary tested HS contraction: test the output of a
moving Jacobian, keep both physical input coordinates. -/
namespace ColdStartV13.GainAxisAdjointEnergy
open Finset ColdStartV13.CumulantMajorant ColdStartV13.GaussianSobolev
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.GainAxisTestedRestriction ColdStartV13.GainAxisJacobianEnergy
open ColdStartV13.GainAxesJacobian
open private hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots

noncomputable section
private abbrev TSlots := PUnit.{1}⊕Fin 2

private def readPair {K : Type*} : K×K ↪ ({j : TSlots // j≠.inl PUnit.unit}→K) where
  toFun p z := z.1.elim (fun _=>p.1) ![p.1,p.2]
  inj' p q h := Prod.ext
    (congrFun h ⟨.inr (0:Fin 2),by simp⟩)
    (congrFun h ⟨.inr (1:Fin 2),by simp⟩)

theorem fixed_output_energy {K : Type*} [Fintype K] (T : Tensor TSlots K) {c : ℝ}
    (h : allTests T (fun _ v=>Real.sqrt (energy v)) c) (u : K→ℝ) :
    (∑ i, ∑ j, (∑ k,u k*T (Sum.elim (fun _=>k) ![i,j]))^2) ≤ c^2*energy u := by
  classical
  let E := readPair (K:=K)
  let f := testAt T (.inl PUnit.unit) u
  have he (p : K×K) : f (E p)=∑ k,u k*T (Sum.elim (fun _=>k) ![p.1,p.2]) := by
    unfold f testAt
    apply sum_congr rfl
    intro k _
    congr 1
    apply congrArg T
    funext j
    cases j with
    | inl a => cases a; simp
    | inr b => simp [E,readPair]; rfl
  have hR : energy (f ∘ E)≤energy f := by
    unfold energy
    rw [show (∑ p, ((f ∘ E) p)^2) = ∑ p ∈ univ.map E, (f p)^2 from
      (sum_map univ E (fun p=>(f p)^2)).symm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _=>sq_nonneg (f v))
  have h0 := h (.inl PUnit.unit) u
  change hsNorm f ≤ c*Real.sqrt (energy u) at h0
  simp only [hsNorm,hsArray_eq_norm] at h0
  have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg (energy f)) h0 2
  rw [Real.sq_sqrt (energy_nonneg f),mul_pow,Real.sq_sqrt (energy_nonneg u)] at h1
  simpa only [energy,Fintype.sum_prod_type,Function.comp_apply,he] using hR.trans h1

universe u
variable {B ι : Type u} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]

/-- Exact output-side test of the actual moving Jacobian. It pays the
same tested coefficient as the fixed input side, without assuming
ordinary Hilbert--Schmidt control of the whole Hessian. -/
theorem jacobian_read_adjoint_hs (f : V (B×ι)→V (B×ι)) (hf : ContDiff ℝ 2 f)
    (c : V (B×ι)) (o p q : B) (w z : V ι) {K : ℝ}
    (hK : allTests (restrictSlots (coeffTensor
      (iteratedFDeriv ℝ 2 f (c+includeBlock p w))) (blockSlots o p q))
      (fun _ v=>Real.sqrt (energy v)) K) :
    let J := fun u : V ι=>fderiv ℝ (fun v : V ι=> f (c+includeBlock p u+includeBlock q v)) 0
    (∑ l,∑ j, (∑ i,z i*(fderiv ℝ J w (basisDir l) (basisDir j) (o,i)))^2) ≤
      K^2*energy (fun i=>z i) := by
  intro J
  let T := restrictSlots (coeffTensor (iteratedFDeriv ℝ 2 f (c+includeBlock p w))) (blockSlots o p q)
  have h := fixed_output_energy T hK (fun i=>z i)
  have hv (i l j : ι) : fderiv ℝ J w (basisDir l) (basisDir j) (o,i) =
      T (Sum.elim (fun _=>i) ![l,j]) := by
    have hJ := fderiv_read_jacobian f hf c (includeBlock p) (includeBlock q) w (basisDir l) (basisDir j)
    change fderiv ℝ J w (basisDir l) (basisDir j) = _ at hJ
    rw [hJ]
    have he : (fun k : Fin 2 => basisDir (blockSlots o p q (.inr k),
        (![l,j] : Fin 2→ι) k)) = ![includeBlock p (basisDir l),includeBlock q (basisDir j)] := by
      funext k
      fin_cases k <;> simp [blockSlots,includeBlock_basis]
    unfold T restrictSlots coeffTensor
    exact congrArg (fun u=>iteratedFDeriv ℝ 2 f (c+includeBlock p w) u (o,i)) he.symm
  simp_rw [hv]
  exact h

end
end ColdStartV13.GainAxisAdjointEnergy
