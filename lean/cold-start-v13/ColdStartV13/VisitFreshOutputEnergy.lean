import ColdStartV13.VisitFreshPiola
import ColdStartV13.VisitFreshProductBasis
namespace ColdStartV13.VisitFreshOutputEnergy
open MeasureTheory ProbabilityTheory Set Real
open ColdStartV13.VisitFreshPiola ColdStartV13.VisitFreshCoordinateEnergy ColdStartV13.VisitFreshProductBasis
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "P" => (X×E)
def liftMap (ψ : P→E) (z : P) : P→L[ℝ]P :=
  let F := ContinuousLinearMap.fst ℝ X E
  let S := ContinuousLinearMap.snd ℝ X E
  let I := ContinuousLinearMap.inl ℝ X E
  F.prod ((Ring.inverse (jac ψ z)).comp (S-((fderiv ℝ ψ z).comp I).comp F))
theorem liftMap_apply (ψ : P→E) (z v : P) : liftMap ψ z v=lift ψ z v := rfl
theorem norm_liftMap (ψ : P→E) (z : P) (hd : ‖fderiv ℝ ψ z‖≤3)
    (hinv : ‖Ring.inverse (jac ψ z)‖≤2) : ‖liftMap ψ z‖≤8 := by
  apply (liftMap ψ z).opNorm_le_bound (by norm_num)
  intro v
  rw [liftMap_apply]
  change max ‖v.1‖ ‖Ring.inverse (jac ψ z) (v.2-fderiv ℝ ψ z (v.1,0))‖ ≤ _
  have h₁ : ‖v.1‖≤‖v‖ := norm_fst_le _
  have h₂ : ‖v.2‖≤‖v‖ := norm_snd_le _
  have hdir : ‖(v.1,(0:E))‖ ≤ ‖v‖ := by simpa using h₁
  have hdy : ‖fderiv ℝ ψ z (v.1,0)‖≤3*‖v‖ :=
    ((fderiv ℝ ψ z).le_opNorm _).trans (mul_le_mul hd hdir (norm_nonneg _) (by norm_num))
  have hdiff : ‖v.2-fderiv ℝ ψ z (v.1,0)‖≤4*‖v‖ := (norm_sub_le _ _).trans (by linarith)
  exact max_le (by linarith [norm_nonneg v]) (((Ring.inverse (jac ψ z)).le_opNorm _).trans
    ((mul_le_mul hinv hdiff (norm_nonneg _) (by norm_num)).trans_eq (by ring)))
variable [FiniteDimensional ℝ E]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
open private inv_data from ColdStartV13.VisitFreshPiola
theorem liftMap_diff (ψ : P→E) (hψ : ContDiff ℝ 2 ψ) (hp : ∀ p,(jac ψ p).det≠0) :
    Differentiable ℝ (liftMap ψ) := by
  let F := ContinuousLinearMap.fst ℝ X E
  let S := ContinuousLinearMap.snd ℝ X E
  let I := ContinuousLinearMap.inl ℝ X E
  have hd := (hψ.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have hJ : Differentiable ℝ (jac ψ) := hd.clm_comp (differentiable_const (c:=ContinuousLinearMap.inr ℝ X E))
  have hInv : Differentiable ℝ (fun p=>Ring.inverse (jac ψ p)) := by
    intro p
    obtain ⟨e,he⟩ := (inv_data (jac ψ p) (hp p)).1
    have h := hasFDerivAt_ringInverse (𝕜:=ℝ) e
    rw [he] at h
    exact (h.comp p (hJ p).hasFDerivAt).differentiableAt
  have hη := hInv.clm_comp ((differentiable_const (c:=S)).sub
    ((hd.clm_comp (differentiable_const (c:=I))).clm_comp (differentiable_const (c:=F))))
  let G := ContinuousLinearMap.inl ℝ X E
  let H := ContinuousLinearMap.inr ℝ X E
  have hm := (differentiable_const (c:=G.comp F)).add ((differentiable_const (c:=H)).clm_comp hη)
  have he : liftMap ψ = fun p=>G.comp F+H.comp ((Ring.inverse (jac ψ p)).comp (S-((fderiv ℝ ψ p).comp I).comp F)) := by
    funext p;apply ContinuousLinearMap.ext;intro v
    exact Prod.ext (by simp [G,H,F,liftMap]) (by simp [G,H,F,S,I,liftMap])
  rw [he]
  exact hm

/-- The full moving output-score covector, not just fixed input directions.
The factor card² is harmless at manuscript polynomial accuracy. -/
theorem score_energy {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ P) (hb : BoundedBasis b)
    [MeasurableSpace E] [BorelSpace E] (γ : Measure E) [IsGaussian γ]
    (ψ : P→E) (hψ : ContDiff ℝ 2 ψ) (hpos : ∀ p,(jac ψ p).det≠0)
    (j : P→ℝ) (hj : ContDiff ℝ 2 j) (x : X) {G R : ℝ}
    (hGrad : ∀ a,‖fderiv ℝ j (x,a)‖≤G*(1+‖a‖))
    (hψ' : ∀ a, ‖fderiv ℝ ψ (x,a)‖≤3) (hI : ∀ a, ‖Ring.inverse (jac ψ (x,a))‖≤2)
    (hDir : ∀ v : P, ‖v‖≤1 → (∫ a, (fderiv ℝ j (x,a) v)^2 ∂γ)≤R) :
    (∫ a, ‖(fderiv ℝ j (x,a)).comp (liftMap ψ (x,a))‖^2 ∂γ) ≤ 64*(Fintype.card ι : ℝ)^2*R := by
  have hg : Continuous (fderiv ℝ j) := hj.continuous_fderiv (by norm_num)
  let ins := fun a : E=>(x,a)
  have hi : Continuous ins := continuous_const.prodMk continuous_id
  have hme : Continuous (fun a=> (fderiv ℝ j (x,a)).comp (liftMap ψ (x,a))) :=
    (hg.comp hi).clm_comp ((liftMap_diff ψ hψ hpos).continuous.comp hi)
  have hGi (i : ι) : Integrable (fun a=>(fderiv ℝ j (x,a) (b i))^2) γ := by
    have he := (VisitFreshAnchoredInterpolation.gaussian_radial_pow γ 2).const_mul (G^2)
    refine he.mono' ((((hg.comp hi).clm_apply continuous_const).pow 2).aestronglyMeasurable) ?_
    filter_upwards with a
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb' := (fderiv ℝ j (x,a)).le_opNorm (b i)
    have h₁ : ‖fderiv ℝ j (x,a) (b i)‖ ≤ G*(1+‖a‖) := hb'.trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hb.point i)).trans (hGrad a))
    have hh := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    simpa only [Real.norm_eq_abs,sq_abs,mul_pow] using hh
  have h := pulled_covector_energy γ b hb.coord (fun a=>fderiv ℝ j (x,a)) (fun a=>liftMap ψ (x,a))
    (fun a=>norm_liftMap ψ (x,a) (hψ' a) (hI a)) ((hme.norm.pow 2).aestronglyMeasurable) hGi (fun i=>hDir _ (hb.point i))
  norm_num only [Nat.reducePow] at h
  exact h
#print axioms norm_liftMap
#print axioms liftMap_diff
#print axioms score_energy
end
end ColdStartV13.VisitFreshOutputEnergy

