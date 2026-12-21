import ColdStartV13.RegSpaceOperatorNorm
import ColdStartV13.ImplicitRowBlockHessian
namespace ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowStarCML ColdStartV13.RegSpaceOperatorNorm
open scoped ContDiff BigOperators
noncomputable section
variable {ι : Type} [Fintype ι]
abbrev P (ι : Type) [Fintype ι] := V ι × V ι
def twoBlock : P ι →L[ℝ] V (Bool×ι) :=
  (includeBlock false).comp (ContinuousLinearMap.fst ℝ (V ι) (V ι)) +
    (includeBlock true).comp (ContinuousLinearMap.snd ℝ (V ι) (V ι))
theorem twoBlock_norm : ‖twoBlock (ι:=ι)‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  change ‖includeBlock false v.1+ includeBlock true v.2‖ ≤ _
  have h := norm_add_le (includeBlock false v.1) (includeBlock true v.2)
  simp only [includeBlock_norm] at h
  linarith only [h,norm_fst_le v,norm_snd_le v]

@[simp] theorem twoBlock_fst (v : P ι) : projectBlock false (twoBlock v)=v.1 := by
  apply PiLp.ext
  intro i
  simp [twoBlock,ContinuousLinearMap.comp_apply]
@[simp] theorem twoBlock_snd (v : P ι) : projectBlock true (twoBlock v)=v.2 := by
  apply PiLp.ext
  intro i
  simp [twoBlock,ContinuousLinearMap.comp_apply]

/-- Convert the actual padded split coefficient into the ordinary joint
center--tape derivative used by the Taylor argument. The product is the
max norm; the two-block insertion costs at most two per slot. -/
theorem physical_split_to_native [DecidableEq ι] {n : ℕ} (hn : 0<n) (f : V (Bool×ι)→V ι)
    (hf : ContDiff ℝ ω f) (z : P ι) {c : ℝ} (hc : 0≤c)
    (h : allSplits (padTensor (rowEmbedding false n) (mixedCoeff (jet f (twoBlock z) n))) c) :
    ‖iteratedFDeriv ℝ n (f ∘ twoBlock) z‖ ≤ n.factorial*c*2^n := by
  classical
  let I := includeBlock (ι:=ι) false
  have hI : allSplits (coeffTensor (jet (I ∘ f) (twoBlock z) n)) c := by
    rw [lifted_output_coeffTensor false f hf]
    exact h
  have hn' := multilinear_norm_le_split hn _ hc hI
  have hJ (v : Fin n→V (Bool×ι)) :
      jet (I ∘ f) (twoBlock z) n v = I (jet f (twoBlock z) n v) := by
    simpa [Function.comp_def] using
      jet_clm_both I f (ContinuousLinearMap.id ℝ (V (Bool×ι))) hf (twoBlock z) n v
  have hp : ‖jet f (twoBlock z) n‖≤c := by
    apply ContinuousMultilinearMap.opNorm_le_bound hc
    intro v
    have he := (jet (I ∘ f) (twoBlock z) n).le_opNorm v
    rw [hJ,includeBlock_norm] at he
    exact he.trans (mul_le_mul_of_nonneg_right hn' (Finset.prod_nonneg (fun _ _=>norm_nonneg _)))
  have hfac : 0<(n.factorial:ℝ) := by positivity
  rw [jet,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hfac.le)] at hp
  have hp' : ‖iteratedFDeriv ℝ n f (twoBlock z)‖ ≤ n.factorial*c := by
    convert mul_le_mul_of_nonneg_left hp hfac.le using 1; field_simp
  rw [twoBlock.iteratedFDeriv_comp_right hf z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul hp' (pow_le_pow_left₀ (norm_nonneg _) twoBlock_norm n)
    (by positivity) (by positivity)
#print axioms physical_split_to_native
end
end ColdStartV13.VisitFreshPhysicalSplit