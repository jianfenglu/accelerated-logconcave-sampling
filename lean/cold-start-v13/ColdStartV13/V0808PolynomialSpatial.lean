import ColdStartV13.VisitHardPolynomialInputs
import ColdStartV13.VisitStackFiniteJetEnvelope

/-! Polynomial chain rule with the quantitative constant kept out of all
conditional moment budgets: only existence of per-fibre analytic cutoff
constants is needed for the spatial integrations by parts. -/
namespace ColdStartV13.V0808PolynomialSpatial
open ContinuousLinearMap
open scoped ContDiff NNReal
open ColdStartV13.VisitHardPolynomialInputs (C1Poly Poly poly_bilinear poly_add c1poly_bilinear)
open ColdStartV13.VisitStackFiniteJetEnvelope (Bounded)
noncomputable section
variable {X Y Z:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z] in
theorem subst {f:Y→Z} {g:X→Y} (hf:Poly f) (hg:Poly g) : Poly (f ∘ g) := by
  obtain ⟨C,hC,m,H⟩ := hf
  obtain ⟨D,hD,n,G⟩ := hg
  refine ⟨C*(1+D)^m,by positivity,n*m,fun x=>?_⟩
  have hn : 1≤(1+‖x‖)^n := one_le_pow₀ (by linarith [norm_nonneg x])
  have hu : 1+‖g x‖≤(1+D)*(1+‖x‖)^n := by nlinarith only [G x,hn]
  exact (H (g x)).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hu m) hC).trans_eq (by rw [mul_pow,pow_mul];ring))

theorem smooth_subst {f:Y→Z} {g:X→Y} (hf:C1Poly f) (hg:C1Poly g) : C1Poly (f ∘ g) := by
  refine ⟨hf.1.comp hg.1,subst hf.2.1 hg.2.1,?_⟩
  have eq : fderiv ℝ (f ∘ g)=(fun x=>(fderiv ℝ f (g x)).comp (fderiv ℝ g x)) :=
    funext (fun x=>fderiv_comp x (hf.1.differentiable_one _) (hg.1.differentiable_one _))
  rw [eq]
  exact poly_bilinear (compL ℝ X Y Z) (subst hf.2.2 hg.2.1) hg.2.2

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem lip {f:X→Y} {L:NNReal} (hf:LipschitzWith L f) : Poly f := by
  refine ⟨‖f 0‖+(L:ℝ),by positivity,1,fun x=>?_⟩
  have h := hf.dist_le_mul x 0
  rw [dist_eq_norm,dist_zero_right] at h
  have hh := norm_le_norm_sub_add (f x) (f 0)
  rw [pow_one]
  nlinarith only [h,hh,L.coe_nonneg,mul_nonneg (norm_nonneg (f 0)) (norm_nonneg x)]

theorem derivative_add {f g:X→Y} (hf:Differentiable ℝ f) (hg:Differentiable ℝ g)
    (hF:C1Poly (fderiv ℝ f)) (hG:C1Poly (fderiv ℝ g)) :
    C1Poly (fderiv ℝ (f+g)) := by
  have e : fderiv ℝ (f+g)=fderiv ℝ f+fderiv ℝ g :=
    funext (fun z=>fderiv_add (hf z) (hg z))
  rw [e]
  refine ⟨hF.1.add hG.1,poly_add hF.2.1 hG.2.1,?_⟩
  rw [show fderiv ℝ (fderiv ℝ f+fderiv ℝ g)=fderiv ℝ (fderiv ℝ f)+fderiv ℝ (fderiv ℝ g) from
    funext (fun x=>fderiv_add (hF.1.differentiable_one x) (hG.1.differentiable_one x))]
  exact poly_add hF.2.2 hG.2.2

theorem derivative_subst {f:Y→Z} {g:X→Y} (hf:Differentiable ℝ f) (hg:C1Poly g)
    (hF:C1Poly (fderiv ℝ f)) (hG:C1Poly (fderiv ℝ g)) : C1Poly (fderiv ℝ (f ∘ g)) := by
  rw [show fderiv ℝ (f ∘ g)=(fun x=>(fderiv ℝ f (g x)).comp (fderiv ℝ g x)) from
    funext (fun z=>fderiv_comp z (hf _) (hg.1.differentiable_one _))]
  exact c1poly_bilinear (compL ℝ X Y Z) (smooth_subst hF hg) hG

theorem two {f:X→Y} (hm:ContDiff ℝ 2 f) {C:ℝ} (hC:0≤C) {n:ℕ}
    (h:∀k,1≤k→k≤2→∀x,‖iteratedFDeriv ℝ k f x‖≤C*(1+‖x‖)^n) : C1Poly (fderiv ℝ f) := by
  refine ⟨hm.fderiv_right (m:=1) (by norm_num),⟨C,hC,n,fun x=>?_⟩,⟨C,hC,n,fun x=>?_⟩⟩
  · simpa only [norm_iteratedFDeriv_one] using h 1 (by decide) (by decide) x
  · simpa only [←norm_iteratedFDeriv_one (fderiv ℝ f),norm_iteratedFDeriv_fderiv] using h 2 (by decide) (by decide) x

theorem bounded {f:X→Y} (hm:ContDiff ℝ 2 f) (h:Bounded f 2) : C1Poly (fderiv ℝ f) := by
  obtain ⟨C,hC,H⟩ := h
  exact two hm (zero_le_one.trans hC) (n:=0) (fun k hk h2 x=>by simpa using H k hk h2 x)

theorem affine (T:X→L[ℝ]Y) (b:Y) :
    let g:=fun x=>T x+b
    C1Poly g ∧ C1Poly (fderiv ℝ g) := by
  intro g
  have l : LipschitzWith ‖T‖₊ g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [g,dist_add_right] using T.lipschitzWith.dist_le_mul x y
  have e : fderiv ℝ g=fun _=>T := funext (fun x=>(T.hasFDerivAt.add_const b).fderiv)
  have p : Poly (fun _:X=>T) := ⟨‖T‖,norm_nonneg _,0,fun x=>by simp⟩
  constructor
  · exact ⟨T.contDiff.add contDiff_const,lip l,by rw [e];exact p⟩
  · rw [e]
    exact ⟨contDiff_const,p,⟨0,le_rfl,0,fun x=>by simp⟩⟩

#print axioms derivative_subst
#print axioms two
end
end ColdStartV13.V0808PolynomialSpatial
