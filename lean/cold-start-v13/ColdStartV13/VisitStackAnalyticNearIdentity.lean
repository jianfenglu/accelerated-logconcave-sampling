import ColdStartV13.VisitStackAnalyticFibreChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace ColdStartV13.VisitStackAnalyticNearIdentity
open Set ContinuousLinearMap
open ColdStartV13.VisitPositionFixedStackChart
open scoped ContDiff NNReal
noncomputable section

section Near
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]

/-- The native product norm is sufficient for the exact smooth
inverse of a small perturbation. No conversion to a spatial
dimension-weighted operator norm is required. -/
theorem analytic_perturbation (P : S→S) (hP : ContDiff ℝ ω P)
    (hsmall : ∀ z,‖fderiv ℝ P z‖≤1/2) :
    ∃ e : S≃ₜS,(∀ z,e z=z+P z) ∧ ContDiff ℝ ω e ∧ ContDiff ℝ ω e.symm := by
  let c : ℝ≥0 := ⟨1/2,by norm_num⟩
  let f := fun z : S=>z+P z
  let L := ContinuousLinearEquiv.refl ℝ S
  have hd := hP.differentiable (by simp)
  have hL : LipschitzWith c P := lipschitzWith_of_nnnorm_fderiv_le hd (fun z=>hsmall z)
  have hh : ApproximatesLinearOn f (L:S→L[ℝ]S) univ c := by
    intro x _ y _
    change ‖(x+P x)-(y+P y)-(x-y)‖≤_
    rw [show (x+P x)-(y+P y)-(x-y)=P x-P y by abel]
    simpa only [dist_eq_norm] using hL.dist_le_mul x y
  have hC : Subsingleton S ∨ c < ‖(L.symm:S→L[ℝ]S)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial S with hs|hn
    · exact Or.inl hs
    · let _ := hn
      right
      change c < ‖ContinuousLinearMap.id ℝ S‖₊⁻¹
      rw [ContinuousLinearMap.nnnorm_id,inv_one]
      exact (show (1/2:ℝ)<1 by norm_num)
  let e := hh.toHomeomorph f hC
  have he : (e:S→S)=f := rfl
  have hsm : ContDiff ℝ ω e := by rw [he]; exact contDiff_id.add hP
  refine ⟨e,fun _=>rfl,hsm,contDiff_iff_contDiffAt.mpr ?_⟩
  intro y
  let z := e.symm y
  let D := fderiv ℝ P z
  have hu : IsUnit ((ContinuousLinearMap.id ℝ S)+D) := by
    have hh := isUnit_one_sub_of_norm_lt_one (x:=-D)
      ((norm_neg D).le.trans_lt ((hsmall z).trans_lt (by norm_num)))
    rw [sub_neg_eq_add] at hh
    exact hh
  obtain ⟨u,hu⟩ := hu
  let der := ContinuousLinearEquiv.ofUnit u
  have hDer : HasFDerivAt e (der:S→L[ℝ]S) z := by
    rw [he]
    change HasFDerivAt f (u:S→L[ℝ]S) z
    rw [hu]
    exact (hasFDerivAt_id z).add (hd z).hasFDerivAt
  exact e.toOpenPartialHomeomorph.contDiffAt_symm (f₀':=der) (mem_univ y) hDer hsm.contDiffAt
end Near

section Fibre
variable {E S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]

theorem analytic_fibre (P : E×S→S) (hP : ContDiff ℝ ω P)
    (hsmall : ∀ z,‖fderiv ℝ P z‖≤1/2) :
    ∃ e : E→S≃S,(∀ z : E×S,e z.1 z.2=z.2+P z) ∧
      ContDiff ℝ ω (fun z : E×S=>e z.1 z.2) ∧
      ContDiff ℝ ω (fun z : E×S=>(e z.1).symm z.2) := by
  let I := inr ℝ E S
  let D := fun z=>I (P z)
  have hD : ContDiff ℝ ω D := I.contDiff.comp hP
  have hI : ‖I‖≤1 := by
    apply opNorm_le_bound _ zero_le_one
    intro z
    simp [I,Prod.norm_def]
  have hDsmall (z : E×S) : ‖fderiv ℝ D z‖≤1/2 := by
    change ‖fderiv ℝ (I ∘ P) z‖≤1/2
    rw [(I.hasFDerivAt.comp z ((hP.differentiable (by simp) z).hasFDerivAt)).fderiv]
    exact (opNorm_comp_le _ _).trans ((mul_le_mul hI (hsmall z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  obtain ⟨g,he,hg,hgi⟩ := analytic_perturbation D hD hDsmall
  let f := g.toEquiv
  have hf (z : E×S) : (f z).1=z.1 := by
    change (g z).1=z.1
    rw [he]
    change z.1+0=z.1
    exact add_zero _
  let e (x : E) : S≃S := ⟨output f x,input f x,input_output f hf x,output_input f hf x⟩
  refine ⟨e,?_,hg.snd,hgi.snd⟩
  intro z
  change (g z).2=z.2+P z
  rw [he]
  rfl
end Fibre

#print axioms analytic_perturbation
#print axioms analytic_fibre
end
end ColdStartV13.VisitStackAnalyticNearIdentity
