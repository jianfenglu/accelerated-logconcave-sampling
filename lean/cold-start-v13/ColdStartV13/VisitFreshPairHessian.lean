import ColdStartV13.VisitFreshPairScore
namespace ColdStartV13.VisitFreshPairHessian
open Set MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.VisitFreshPullback ColdStartV13.VisitFreshPairEnergy
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianConvolution ColdStartV13.GaussianObservation
open ColdStartV13.GaussianObservationTwo ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ContDiff NNReal
noncomputable section
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Tape" => (E×E)
local notation "Joint" => (E×(E×E))
private local instance : NormedAddCommGroup (Tape→L[ℝ]Tape) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Tape→L[ℝ]Tape) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (Joint→L[ℝ](Tape→L[ℝ]Tape)) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Joint→L[ℝ](Tape→L[ℝ]Tape)) := ContinuousLinearMap.toNormedSpace
open ColdStartV13.VisitFreshPairScore
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private def trMap : (Tape→L[ℝ]Tape) →L[ℝ] ℝ :=
  ({ toFun := fun A : (Tape→L[ℝ]Tape) => LinearMap.trace ℝ Tape A.toLinearMap
     map_add' := fun A B => (LinearMap.trace ℝ Tape).map_add A.toLinearMap B.toLinearMap
     map_smul' := fun t A => (LinearMap.trace ℝ Tape).map_smul t A.toLinearMap } : (Tape→L[ℝ]Tape) →ₗ[ℝ] ℝ).mkContinuous
     ((2*Module.finrank ℝ E)) (fun A => by change ‖LinearMap.trace ℝ Tape A.toLinearMap‖ ≤ _; exact trace_pair A)
omit [MeasurableSpace E] [BorelSpace E] in
private theorem inverse_jet {P' : Type u} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    (D : P' → (Tape→L[ℝ]Tape)) {z : P'} (hD : DifferentiableAt ℝ D z) (hpos : 0 < (D z).det) :
    let J := fun x => Ring.inverse (D x)
    HasFDerivAt J ((-ContinuousLinearMap.mulLeftRight ℝ (Tape→L[ℝ]Tape) (J z) (J z)).comp (fderiv ℝ D z)) z := by
  intro J
  let U := ((D z).toLinearMap.equivOfDetNeZero hpos.ne').toContinuousLinearEquiv
  let e : (Tape→L[ℝ]Tape)ˣ := ⟨U,U.symm,ContinuousLinearMap.ext (fun x => U.apply_symm_apply x),ContinuousLinearMap.ext (fun x => U.symm_apply_apply x)⟩
  have he : (e:(Tape→L[ℝ]Tape)) = D z := rfl
  have hi : (↑e⁻¹:(Tape→L[ℝ]Tape)) = J z := by dsimp [J]; rw [←he,Ring.inverse_unit]
  have h := hasFDerivAt_ringInverse (𝕜:=ℝ) (R:=(Tape→L[ℝ]Tape)) e
  rw [he,hi] at h
  exact h.comp z hD.hasFDerivAt
omit [MeasurableSpace E] [BorelSpace E] in
theorem jacobi_trace_jet {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (D : B → (Tape→L[ℝ]Tape)) {z : B} (hD : DifferentiableAt ℝ D z)
    (hD₂ : DifferentiableAt ℝ (fderiv ℝ D) z) (hpos : 0<(D z).det) (v w : B) :
    let J := fun x => Ring.inverse (D x)
    let K := fderiv ℝ D z
    let H := fderiv ℝ (fderiv ℝ D) z
    fderiv ℝ (fun p => LinearMap.trace ℝ Tape (((J p).comp ((fderiv ℝ D p) v)).toLinearMap)) z w =
      LinearMap.trace ℝ Tape (((J z).comp ((H w) v) -
        ((((J z).comp (K w)).comp (J z)).comp (K v))).toLinearMap) := by
  intro J K H
  have hJ := inverse_jet D hD hpos
  have hK := hD₂.hasFDerivAt.clm_apply (hasFDerivAt_const (x:=z) v)
  have hg := hJ.clm_comp hK
  have h := (trMap (E:=E)).hasFDerivAt.comp z hg
  have he := congrArg (fun M : B→L[ℝ] ℝ => M w) h.fderiv
  change fderiv ℝ (fun p => LinearMap.trace ℝ Tape (((J p).comp ((fderiv ℝ D p) v)).toLinearMap)) z w = _ at he
  rw [he]
  change LinearMap.trace ℝ Tape ((J z).comp ((K.comp (0 : B→L[ℝ] B) + H.flip v) w) +
       ((-(J z * K w * J z)).comp (K v))).toLinearMap = _
  congr 2
  apply ContinuousLinearMap.ext
  intro x
  simp [ContinuousLinearMap.comp_apply,sub_eq_add_neg]
omit [MeasurableSpace E] [BorelSpace E] in
theorem jacobi_trace_second_bound 
    (J : (Tape→L[ℝ]Tape)) (K : Joint→L[ℝ](Tape→L[ℝ]Tape)) (H : Joint→L[ℝ](Joint→L[ℝ](Tape→L[ℝ]Tape))) (v w : Joint) :
    |LinearMap.trace ℝ Tape ((J.comp ((H w) v) - (((J.comp (K w)).comp J).comp (K v))).toLinearMap)| ≤
    ((2*Module.finrank ℝ E))*(‖J‖*‖H‖+‖J‖^2*‖K‖^2)*‖w‖*‖v‖ := by
  have hH : ‖(H w) v‖ ≤ ‖H‖*‖w‖*‖v‖ :=
    ((H w).le_opNorm v).trans (mul_le_mul_of_nonneg_right (H.le_opNorm w) (norm_nonneg _))
  have h₁ := (J.opNorm_comp_le ((H w) v)).trans (mul_le_mul_of_nonneg_left hH (norm_nonneg _))
  have h₂ := (J.opNorm_comp_le (K w)).trans (mul_le_mul_of_nonneg_left (K.le_opNorm w) (norm_nonneg _))
  have h₃ := ((J.comp (K w)).opNorm_comp_le J).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  have h₄ := (((J.comp (K w)).comp J).opNorm_comp_le (K v)).trans
    (mul_le_mul h₃ (K.le_opNorm v) (norm_nonneg _) (by positivity))
  have h₅ := (norm_sub_le (J.comp ((H w) v)) (((J.comp (K w)).comp J).comp (K v))).trans (add_le_add h₁ h₄)
  exact ((trace_pair _).trans (mul_le_mul_of_nonneg_left h₅ (by positivity))).trans_eq (by ring)
/-- Full native second directional expression, including the negative
inverse-Jacobian square term. The data are the actual local chart, smoothed
force, and their derivatives, never a proposed density Hessian estimate. -/
theorem pair_second {F : E→ℝ} (hF : ContDiff ℝ 1 F) {L : NNReal} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun u => exp (-F u)) (volume : Measure E))
    {r : ℝ} (g₁ g₂ : ℝ) (hr : 0<r) (hs : 0<noiseScale g₁ g₂)
    (θ : E→Tape≃ᵐTape) (D : Joint→Tape→L[ℝ]Tape) (hD : ∀ p,0<(D p).det) (z v w : Joint) :
    let μ := gibbs F
    let ψ := fun p : Joint => θ p.1 p.2
    let Q := fun p : Joint => meanForce μ F (r*noiseScale g₁ g₂) (p.1+r • (g₁ • (ψ p).1+g₂ • (ψ p).2))
    let Q₀ := fun p : Joint => meanForce μ F r p.1
    let R := fun p : Joint => ((ψ p).1+(r*g₁) • Q p,(ψ p).2+(r*g₂) • Q p)
    let j := fun p : Joint => chartLog gaussianPairPDF
      (fun y=>gaussianPairPDF y*pairForceWeight μ p.1 r g₁ g₂ y) (θ p.1) (fun a=>D (p.1,a)) p.2
    let J := Ring.inverse (D z)
    let K := fderiv ℝ D z
    let H := fderiv ℝ (fderiv ℝ D) z
    let dψ := fderiv ℝ ψ z
    let ddψ := fderiv ℝ (fderiv ℝ ψ) z
    let dQ := fderiv ℝ Q z
    Differentiable ℝ ψ → Differentiable ℝ D → DifferentiableAt ℝ (fderiv ℝ ψ) z →
    DifferentiableAt ℝ (fderiv ℝ D) z → DifferentiableAt ℝ Q z → DifferentiableAt ℝ Q₀ z →
    fderiv ℝ (fun p=>fderiv ℝ j p v) z w =
      inner ℝ (dQ w-(fderiv ℝ Q₀ z) w) v.1 +
      (inner ℝ (R z).1 (ddψ w v).1 + inner ℝ ((dψ w).1+(r*g₁) • dQ w) (dψ v).1)+
      (inner ℝ (R z).2 (ddψ w v).2 + inner ℝ ((dψ w).2+(r*g₂) • dQ w) (dψ v).2)-
      inner ℝ w.2.1 v.2.1-inner ℝ w.2.2 v.2.2-
      LinearMap.trace ℝ Tape ((J.comp ((H w) v)-(((J.comp (K w)).comp J).comp (K v))).toLinearMap) := by
  intro μ ψ Q Q₀ R j J K H dψ ddψ dQ hψ hd hψ₂ hd₂ hQ hQ₀
  let tr := fun p : Joint => LinearMap.trace ℝ Tape (((Ring.inverse (D p)).comp ((fderiv ℝ D p) v)).toLinearMap)
  have he (p : Joint) : fderiv ℝ j p v = inner ℝ (Q p-Q₀ p) v.1 +
    inner ℝ (R p).1 ((fderiv ℝ ψ p) v).1 + inner ℝ (R p).2 ((fderiv ℝ ψ p) v).2 -
    inner ℝ p.2.1 v.2.1-inner ℝ p.2.2 v.2.2-tr p := by
    let U := ((D p).toLinearMap.equivOfDetNeZero (hD p).ne').toContinuousLinearEquiv
    let e : (Tape→L[ℝ]Tape)ˣ := ⟨U,U.symm,ContinuousLinearMap.ext (fun x => U.apply_symm_apply x),ContinuousLinearMap.ext (fun x => U.symm_apply_apply x)⟩
    have he' : (e:Tape→L[ℝ]Tape)=D p := rfl
    have hInv : Ring.inverse (D p)=(U.symm : Tape→L[ℝ]Tape) := by rw [←he',Ring.inverse_unit];rfl
    simp only [tr,hInv]
    exact pair_direction hF hL hZ g₁ g₂ hr hs θ D hD p _ (hψ p).hasFDerivAt _ (hd p).hasFDerivAt U rfl v
  have hR₁ := (hψ z).hasFDerivAt.fst.add (hQ.hasFDerivAt.const_smul (r*g₁))
  have hR₂ := (hψ z).hasFDerivAt.snd.add (hQ.hasFDerivAt.const_smul (r*g₂))
  have h1 := (hQ.hasFDerivAt.sub hQ₀.hasFDerivAt).inner ℝ (hasFDerivAt_const (x:=z) v.1)
  have hev := hψ₂.hasFDerivAt.clm_apply (hasFDerivAt_const (x:=z) v)
  have h2 := hR₁.inner ℝ hev.fst
  have h3 := hR₂.inner ℝ hev.snd
  let S := ContinuousLinearMap.snd ℝ E Tape
  have h4 := S.hasFDerivAt.fst.inner ℝ (hasFDerivAt_const (x:=z) v.2.1)
  have h5 := S.hasFDerivAt.snd.inner ℝ (hasFDerivAt_const (x:=z) v.2.2)
  have hJ := inverse_jet D (hd z) (hD z)
  have hdv := hd₂.hasFDerivAt.clm_apply (hasFDerivAt_const (x:=z) v)
  have htr : DifferentiableAt ℝ tr z := by
    change DifferentiableAt ℝ ((trMap (E:=E)) ∘ (fun p => (Ring.inverse (D p)).comp ((fderiv ℝ D p) v))) z
    exact ((trMap (E:=E)).hasFDerivAt.comp z (hJ.clm_comp hdv)).differentiableAt
  have ht := congrArg (fun M : Joint→L[ℝ]ℝ => M w) (((((h1.add h2).add h3).sub h4).sub h5).sub htr.hasFDerivAt).fderiv
  rw [funext he]
  change fderiv ℝ (fun p => inner ℝ (Q p-Q₀ p) v.1 +
    inner ℝ (R p).1 ((fderiv ℝ ψ p) v).1 + inner ℝ (R p).2 ((fderiv ℝ ψ p) v).2 -
    inner ℝ p.2.1 v.2.1-inner ℝ p.2.2 v.2.2-tr p) z w = _ at ht
  rw [ht]
  have hh := jacobi_trace_jet D (hd z) hd₂ (hD z) v w
  change fderiv ℝ tr z w = _ at hh
  simp only [add_apply,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply,zero_apply,inner_zero_right,zero_add,smul_apply,ContinuousLinearMap.flip_apply,hh,map_zero]
  rfl
private local instance : NormedAddCommGroup (Joint→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Joint→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (Joint→L[ℝ]Tape) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Joint→L[ℝ]Tape) := ContinuousLinearMap.toNormedSpace
theorem pair_hessian_norm {F : E→ℝ} (hF : ContDiff ℝ 1 F) {L : NNReal} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun u => exp (-F u)) (volume : Measure E))
    {r : ℝ} (g₁ g₂ : ℝ) (hr : 0<r) (hs : 0<noiseScale g₁ g₂)
    (θ : E→Tape≃ᵐTape) (D : Joint→Tape→L[ℝ]Tape) (hD : ∀ p,0<(D p).det) (z : Joint) :
    let μ := gibbs F
    let ψ := fun p : Joint => θ p.1 p.2
    let Q := fun p : Joint => meanForce μ F (r*noiseScale g₁ g₂) (p.1+r • (g₁ • (ψ p).1+g₂ • (ψ p).2))
    let Q₀ := fun p : Joint => meanForce μ F r p.1
    let R := fun p : Joint => ((ψ p).1+(r*g₁) • Q p,(ψ p).2+(r*g₂) • Q p)
    let j := fun p : Joint => chartLog gaussianPairPDF
      (fun y=>gaussianPairPDF y*pairForceWeight μ p.1 r g₁ g₂ y) (θ p.1) (fun a=>D (p.1,a)) p.2
    let J := Ring.inverse (D z)
    let K := fderiv ℝ D z
    let H := fderiv ℝ (fderiv ℝ D) z
    let dψ := fderiv ℝ ψ z
    let ddψ := fderiv ℝ (fderiv ℝ ψ) z
    let dQ := fderiv ℝ Q z
    Differentiable ℝ ψ → Differentiable ℝ D → DifferentiableAt ℝ (fderiv ℝ ψ) z →
    DifferentiableAt ℝ (fderiv ℝ D) z → DifferentiableAt ℝ Q z → DifferentiableAt ℝ Q₀ z →
    ‖fderiv ℝ (fderiv ℝ j) z‖ ≤
      ‖dQ‖+‖fderiv ℝ Q₀ z‖ + 2*‖R z‖*‖ddψ‖ +
      (2*‖dψ‖+(‖r*g₁‖+‖r*g₂‖)*‖dQ‖)*‖dψ‖+2+
      (2*Module.finrank ℝ E)*(‖J‖*‖H‖+‖J‖^2*‖K‖^2) := by
  intro μ ψ Q Q₀ R j J K H dψ ddψ dQ hψ hd hψ₂ hd₂ hQ hQ₀
  by_cases hj : DifferentiableAt ℝ (fderiv ℝ j) z
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have he := pair_second hF hL hZ g₁ g₂ hr hs θ D hD z v w hψ hd hψ₂ hd₂ hQ hQ₀
    have hv := congrArg (fun A : Joint→L[ℝ]ℝ => A w)
      (hj.hasFDerivAt.clm_apply (hasFDerivAt_const (x:=z) v)).fderiv
    simp only [add_apply,ContinuousLinearMap.comp_apply,zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply] at hv
    change fderiv ℝ (fun p=>fderiv ℝ j p v) z w = _ at hv
    have hnorm₂ : ‖ddψ w v‖ ≤ ‖ddψ‖*‖w‖*‖v‖ :=
      ((ddψ w).le_opNorm v).trans (mul_le_mul_of_nonneg_right (ddψ.le_opNorm w) (norm_nonneg _))
    have hip (x y : E) (X Y : ℝ) (hx : ‖x‖≤X) (hy : ‖y‖≤Y) :
        |inner ℝ x y| ≤ X*Y := (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
    have hn (B T : E) (g : ℝ) (hx : ‖B‖≤‖dψ‖*‖w‖) (hy : ‖T‖≤‖dQ‖*‖w‖) :
        ‖B+g • T‖ ≤ (‖dψ‖+‖g‖*‖dQ‖)*‖w‖ := by
      have h := norm_add_le B (g • T)
      rw [norm_smul] at h
      exact (h.trans (add_le_add hx (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))).trans_eq (by ring)
    have h₀ := hip _ _ _ _ ((norm_sub_le (dQ w) (fderiv ℝ Q₀ z w)).trans
      (add_le_add (dQ.le_opNorm w) ((fderiv ℝ Q₀ z).le_opNorm w))) (norm_fst_le v)
    have h₁ := hip _ _ _ _ (norm_fst_le (R z)) ((norm_fst_le (ddψ w v)).trans hnorm₂)
    have h₂ := hip _ _ _ _ (hn _ _ (r*g₁) ((norm_fst_le (dψ w)).trans (dψ.le_opNorm w)) (dQ.le_opNorm w))
      ((norm_fst_le (dψ v)).trans (dψ.le_opNorm v))
    have h₃ := hip _ _ _ _ (norm_snd_le (R z)) ((norm_snd_le (ddψ w v)).trans hnorm₂)
    have h₄ := hip _ _ _ _ (hn _ _ (r*g₂) ((norm_snd_le (dψ w)).trans (dψ.le_opNorm w)) (dQ.le_opNorm w))
      ((norm_snd_le (dψ v)).trans (dψ.le_opNorm v))
    have h₅ := hip _ _ _ _ ((norm_fst_le w.2).trans (norm_snd_le w)) ((norm_fst_le v.2).trans (norm_snd_le v))
    have h₆ := hip _ _ _ _ ((norm_snd_le w.2).trans (norm_snd_le w)) ((norm_snd_le v.2).trans (norm_snd_le v))
    have h₇ := jacobi_trace_second_bound J K H v w
    rw [Real.norm_eq_abs,←hv,he]
    change |inner ℝ (dQ w-fderiv ℝ Q₀ z w) v.1 +
      (inner ℝ (R z).1 (ddψ w v).1+inner ℝ ((dψ w).1+(r*g₁) • dQ w) (dψ v).1)+
      (inner ℝ (R z).2 (ddψ w v).2+inner ℝ ((dψ w).2+(r*g₂) • dQ w) (dψ v).2)-
      inner ℝ w.2.1 v.2.1-inner ℝ w.2.2 v.2.2-LinearMap.trace ℝ Tape _| ≤ _
    calc _ ≤ _ := abs_sub _ _
         _ ≤ _ := add_le_add (abs_sub _ _) h₇
         _ ≤ _ := add_le_add (add_le_add (abs_sub _ _) h₆) le_rfl
         _ ≤ _ := add_le_add (add_le_add (add_le_add (abs_add_le _ _) h₅) le_rfl) le_rfl
         _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (abs_add_le _ _) ((abs_add_le _ _).trans (add_le_add h₃ h₄))) le_rfl) le_rfl) le_rfl
         _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h₀ ((abs_add_le _ _).trans (add_le_add h₁ h₂))) le_rfl) le_rfl) le_rfl) le_rfl
         _ = _ := by ring
  · rw [fderiv_zero_of_not_differentiableAt hj,ContinuousLinearMap.opNorm_zero]
    positivity

#print axioms pair_hessian_norm
#print axioms pair_second
#print axioms jacobi_trace_second_bound
end
end ColdStartV13.VisitFreshPairHessian