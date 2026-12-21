import ColdStartV13.VisitFreshPhysicalSplit
namespace ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowStarCML ColdStartV13.RegSpaceOperatorNorm
open scoped ContDiff BigOperators
noncomputable section
variable {ι : Type} [Fintype ι]
theorem physical_split_to_native' {B X : Type} [Fintype B] [DecidableEq B] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (out : B) (P₀ : X→L[ℝ]V (B×ι)) {k : ℝ} (hP : ‖P₀‖≤k) {n : ℕ} (hn : 0<n) (f : V (B×ι)→V ι)
    (hf : ContDiff ℝ ω f) (z : X) {c : ℝ} (hc : 0≤c)
    (h : allSplits (padTensor (rowEmbedding out n) (mixedCoeff (jet f (P₀ z) n))) c) :
    ‖iteratedFDeriv ℝ n (f ∘ P₀) z‖ ≤ n.factorial*c*k^n := by
  classical
  let I := includeBlock (ι:=ι) out
  have hI : allSplits (coeffTensor (jet (I ∘ f) (P₀ z) n)) c := by
    rw [lifted_output_coeffTensor out f hf]
    exact h
  have hn' := multilinear_norm_le_split hn _ hc hI
  have hJ (v : Fin n→V (B×ι)) :
      jet (I ∘ f) (P₀ z) n v = I (jet f (P₀ z) n v) := by
    simpa [Function.comp_def] using
      jet_clm_both I f (ContinuousLinearMap.id ℝ (V (B×ι))) hf (P₀ z) n v
  have hp : ‖jet f (P₀ z) n‖≤c := by
    apply ContinuousMultilinearMap.opNorm_le_bound hc
    intro v
    have he := (jet (I ∘ f) (P₀ z) n).le_opNorm v
    rw [hJ,includeBlock_norm] at he
    exact he.trans (mul_le_mul_of_nonneg_right hn' (Finset.prod_nonneg (fun _ _=>norm_nonneg _)))
  have hfac : 0<(n.factorial:ℝ) := by positivity
  rw [jet,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hfac.le)] at hp
  have hp' : ‖iteratedFDeriv ℝ n f (P₀ z)‖ ≤ n.factorial*c := by
    convert mul_le_mul_of_nonneg_left hp hfac.le using 1; field_simp
  rw [P₀.iteratedFDeriv_comp_right hf z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul hp' (pow_le_pow_left₀ (norm_nonneg _) hP n)
    (by positivity) (by positivity)

abbrev Triple (ι : Type) [Fintype ι] := V ι × (V ι × V ι)
def threeBlock : Triple ι →L[ℝ] V (Option Bool×ι) :=
  let snd := ContinuousLinearMap.snd ℝ (V ι) (V ι×V ι)
  (includeBlock none).comp (ContinuousLinearMap.fst ℝ (V ι) (V ι×V ι))+
  (includeBlock (some false)).comp ((ContinuousLinearMap.fst ℝ (V ι) (V ι)).comp snd)+
  (includeBlock (some true)).comp ((ContinuousLinearMap.snd ℝ (V ι) (V ι)).comp snd)
theorem threeBlock_norm : ‖threeBlock (ι:=ι)‖≤3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  change ‖includeBlock none z.1 + includeBlock (some false) z.2.1 + includeBlock (some true) z.2.2‖ ≤ _
  have h := (norm_add_le (includeBlock none z.1 + includeBlock (some false) z.2.1) (includeBlock (some true) z.2.2)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  simp only [includeBlock_norm] at h
  linarith only [h,norm_fst_le z,(norm_fst_le z.2).trans (norm_snd_le z),(norm_snd_le z.2).trans (norm_snd_le z)]
@[simp] theorem threeBlock_none (z : Triple ι) : projectBlock none (threeBlock z)=z.1 := by
  apply PiLp.ext
  intro i
  simp [threeBlock,ContinuousLinearMap.comp_apply]
@[simp] theorem threeBlock_W (z : Triple ι) : projectBlock (some false) (threeBlock z)=z.2.1 := by
  apply PiLp.ext
  intro i
  simp [threeBlock,ContinuousLinearMap.comp_apply]
@[simp] theorem threeBlock_G (z : Triple ι) : projectBlock (some true) (threeBlock z)=z.2.2 := by
  apply PiLp.ext
  intro i
  simp [threeBlock,ContinuousLinearMap.comp_apply]
#print axioms threeBlock_norm
#print axioms physical_split_to_native'
end
end ColdStartV13.VisitFreshPhysicalTriple