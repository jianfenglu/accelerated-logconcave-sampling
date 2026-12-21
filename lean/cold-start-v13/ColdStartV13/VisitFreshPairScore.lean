import ColdStartV13.VisitFreshPairEnergy
namespace ColdStartV13.VisitFreshPairScore
open Set MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.VisitFreshPullback ColdStartV13.VisitFreshPairEnergy
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianConvolution ColdStartV13.GaussianObservation
open ColdStartV13.GaussianObservationTwo ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ContDiff NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Tape" => (E×E)
local notation "Joint" => (E×(E×E))
private local instance : NormedAddCommGroup (Tape→L[ℝ]Tape) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Tape→L[ℝ]Tape) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (Joint→L[ℝ](Tape→L[ℝ]Tape)) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Joint→L[ℝ](Tape→L[ℝ]Tape)) := ContinuousLinearMap.toNormedSpace
/-- Directional center-and-pair score, with the two Gaussian rows kept
separate instead of using a fictitious Euclidean norm on the max product. -/
theorem pair_direction {F : E→ℝ} (hF : ContDiff ℝ 1 F) {L : NNReal} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun u => exp (-F u)) (volume : Measure E))
    {r : ℝ} (g₁ g₂ : ℝ) (hr : 0<r) (hs : 0<noiseScale g₁ g₂)
    (θ : E→Tape≃ᵐTape) (D : Joint→Tape→L[ℝ]Tape) (hD : ∀ p, 0<(D p).det)
    (z : Joint) (dθ : Joint→L[ℝ]Tape) (hθ : HasFDerivAt (fun p : Joint=>θ p.1 p.2) dθ z)
    (dD : Joint→L[ℝ](Tape→L[ℝ]Tape)) (hd : HasFDerivAt D dD z)
    (U : Tape ≃L[ℝ] Tape) (hU : D z = (U : Tape→L[ℝ]Tape)) (v : Joint) :
    let μ := gibbs F
    let T := θ z.1 z.2
    let Q := meanForce μ F (r*noiseScale g₁ g₂) (z.1+r • (g₁ • T.1+g₂ • T.2))
    let Q₀ := meanForce μ F r z.1
    let j := fun p : Joint => chartLog gaussianPairPDF
      (fun y=>gaussianPairPDF y*pairForceWeight μ p.1 r g₁ g₂ y) (θ p.1) (fun a=>D (p.1,a)) p.2
    fderiv ℝ j z v = inner ℝ (Q-Q₀) v.1 +
      inner ℝ (T.1+(r*g₁) • Q) (dθ v).1 + inner ℝ (T.2+(r*g₂) • Q) (dθ v).2 -
      inner ℝ z.2.1 v.2.1-inner ℝ z.2.2 v.2.2-
      LinearMap.trace ℝ Tape (((U.symm : Tape→L[ℝ]Tape).comp (dD v)).toLinearMap) := by
  intro μ T Q Q₀ j
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let ψ := fun p : Joint => θ p.1 p.2
  let W := smoothedPotential μ (r*noiseScale g₁ g₂)
  let W₀ := smoothedPotential μ r
  let y := z.1+r • (g₁ • T.1+g₂ • T.2)
  let X := ContinuousLinearMap.fst ℝ E Tape
  let S := ContinuousLinearMap.snd ℝ E Tape
  let I := ContinuousLinearMap.fst ℝ E E
  let J := ContinuousLinearMap.snd ℝ E E
  let C := X+r • (g₁ • (I.comp dθ) + g₂ • (J.comp dθ))
  have hc : HasFDerivAt (fun p : Joint => p.1+r • (g₁ • (ψ p).1+g₂ • (ψ p).2)) C z :=
    X.hasFDerivAt.add (((hθ.fst.const_smul g₁).add (hθ.snd.const_smul g₂)).const_smul r)
  have hw := (smoothedPotential_contDiff μ (mul_pos hr hs)).differentiable (by norm_num : (2:ℕ∞ω) ≠ 0)
  have hw₀ := (smoothedPotential_contDiff μ hr).differentiable (by norm_num : (2:ℕ∞ω) ≠ 0)
  have hW := (hw y).hasFDerivAt.comp z hc
  have hW₀ := (hw₀ z.1).hasFDerivAt.comp z X.hasFDerivAt
  have hpost : Q=gradient W y := meanForce_eq_gradient_smoothed hF hL hZ (mul_pos hr hs) y
  have hpre : Q₀=gradient W₀ z.1 := meanForce_eq_gradient_smoothed hF hL hZ hr z.1
  let logD := fun p => log (D p).det
  have hlog : DifferentiableAt ℝ logD z := by
    change DifferentiableAt ℝ (Real.log ∘ (fun B : Tape→L[ℝ]Tape => B.det) ∘ D) z
    exact (Real.differentiableAt_log (hD z).ne').comp z ((ClockJacobi.det_differentiable _).comp z hd.differentiableAt)
  have h₁ := (((hθ.fst.norm_sq.add hθ.snd.norm_sq).sub (S.hasFDerivAt.fst.norm_sq)).sub S.hasFDerivAt.snd.norm_sq).const_smul (1/2:ℝ)
  have hfull := (((h₁.add hW).sub hW₀).sub hlog.hasFDerivAt).fderiv
  have he : j=fun p : Joint => (1/2:ℝ)*(‖(ψ p).1‖^2+‖(ψ p).2‖^2-‖p.2.1‖^2-‖p.2.2‖^2)+
      W (p.1+r • (g₁ • (ψ p).1+g₂ • (ψ p).2))-W₀ p.1-logD p :=
    funext (fun p=>pair_chartLog_energy μ p.1 g₁ g₂ hr hs (θ p.1) _ (fun a=>hD (p.1,a)) p.2)
  rw [he]
  change fderiv ℝ _ z v = _
  rw [show fderiv ℝ (fun p : Joint =>
      (1/2:ℝ)*(‖(ψ p).1‖^2+‖(ψ p).2‖^2-‖p.2.1‖^2-‖p.2.2‖^2)+
      W (p.1+r • (g₁ • (ψ p).1+g₂ • (ψ p).2))-W₀ p.1-logD p) z = _ from hfull]
  have htr := ClockJacobi.logDet_fderiv_apply hd U hU (hD z) v
  change fderiv ℝ logD z v = _ at htr
  have hW' (u : E) : fderiv ℝ W y u = inner ℝ (gradient W y) u := inner_gradient_left.symm
  have hW₀' (u : E) : fderiv ℝ W₀ z.1 u = inner ℝ (gradient W₀ z.1) u := inner_gradient_left.symm
  simp only [sub_apply,add_apply,smul_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,
    smul_eq_mul,two_smul]
  change (1/2:ℝ)*((inner ℝ T.1 (dθ v).1+inner ℝ T.1 (dθ v).1)+(inner ℝ T.2 (dθ v).2+inner ℝ T.2 (dθ v).2)-
      (inner ℝ z.2.1 v.2.1+inner ℝ z.2.1 v.2.1)-(inner ℝ z.2.2 v.2.2+inner ℝ z.2.2 v.2.2))+
      fderiv ℝ W y (v.1+r • (g₁ • (dθ v).1+g₂ • (dθ v).2))-fderiv ℝ W₀ z.1 v.1-fderiv ℝ logD z v = _
  rw [htr,hpost,hpre,hW',hW₀']
  simp only [inner_sub_left,inner_add_left,inner_add_right,real_inner_smul_right,real_inner_smul_left]
  ring
theorem pair_gradient_cap {F : E→ℝ} (hF : ContDiff ℝ 1 F) {L : NNReal} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun u => exp (-F u)) (volume : Measure E))
    {r : ℝ} (g₁ g₂ : ℝ) (hr : 0<r) (hs : 0<noiseScale g₁ g₂)
    (θ : E→Tape≃ᵐTape) (D : Joint→Tape→L[ℝ]Tape) (hD : ∀ p, 0<(D p).det)
    (z : Joint) (dθ : Joint→L[ℝ]Tape) (hθ : HasFDerivAt (fun p : Joint=>θ p.1 p.2) dθ z)
    (dD : Joint→L[ℝ](Tape→L[ℝ]Tape)) (hd : HasFDerivAt D dD z)
    (U : Tape ≃L[ℝ] Tape) (hU : D z = (U : Tape→L[ℝ]Tape)) :
    let μ := gibbs F
    let T := θ z.1 z.2
    let Q := meanForce μ F (r*noiseScale g₁ g₂) (z.1+r • (g₁ • T.1+g₂ • T.2))
    let Q₀ := meanForce μ F r z.1
    let j := fun p : Joint => chartLog gaussianPairPDF
      (fun y=>gaussianPairPDF y*pairForceWeight μ p.1 r g₁ g₂ y) (θ p.1) (fun a=>D (p.1,a)) p.2
    ‖fderiv ℝ j z‖ ≤ ‖Q-Q₀‖ + 2*‖(T.1+(r*g₁) • Q,T.2+(r*g₂) • Q)‖*‖dθ‖ +
      2*‖z.2‖ + (2*Module.finrank ℝ E)*‖(U.symm : Tape→L[ℝ]Tape)‖*‖dD‖ := by
  intro μ T Q Q₀ j
  let R : Tape := (T.1+(r*g₁) • Q,T.2+(r*g₂) • Q)
  let Inv := (U.symm : Tape→L[ℝ]Tape)
  have hd₀ : 0≤(Module.finrank ℝ E:ℝ) := Nat.cast_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have h := pair_direction hF hL hZ g₁ g₂ hr hs θ D hD z dθ hθ dD hd U hU v
  change fderiv ℝ j z v = inner ℝ (Q-Q₀) v.1+inner ℝ R.1 (dθ v).1+inner ℝ R.2 (dθ v).2-
    inner ℝ z.2.1 v.2.1-inner ℝ z.2.2 v.2.2-
    LinearMap.trace ℝ Tape ((Inv.comp (dD v)).toLinearMap) at h
  have hi (x y : E) (X Y : ℝ) (hx : ‖x‖≤X) (hy : ‖y‖≤Y) :
      |inner ℝ x y| ≤ X*Y := (abs_real_inner_le_norm _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have h₁ := hi _ _ _ _ (le_refl ‖Q-Q₀‖) (norm_fst_le v)
  have h₂ := hi _ _ _ _ (norm_fst_le R) ((norm_fst_le (dθ v)).trans (dθ.le_opNorm v))
  have h₃ := hi _ _ _ _ (norm_snd_le R) ((norm_snd_le (dθ v)).trans (dθ.le_opNorm v))
  have h₄ := hi _ _ _ _ (norm_fst_le z.2) ((norm_fst_le v.2).trans (norm_snd_le v))
  have h₅ := hi _ _ _ _ (norm_snd_le z.2) ((norm_snd_le v.2).trans (norm_snd_le v))
  have h₆ := (trace_pair (Inv.comp (dD v))).trans (mul_le_mul_of_nonneg_left
    ((Inv.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (dD.le_opNorm v) (norm_nonneg _))) (by positivity))
  rw [Real.norm_eq_abs,h]
  calc _ ≤ _ := abs_sub _ _
       _ ≤ _ := add_le_add (abs_sub _ _) h₆
       _ ≤ _ := add_le_add (add_le_add (abs_sub _ _) h₅) le_rfl
       _ ≤ _ := add_le_add (add_le_add (add_le_add (abs_add_le _ _) h₄) le_rfl) le_rfl
       _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (abs_add_le _ _) h₃) le_rfl) le_rfl) le_rfl
       _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) le_rfl) le_rfl) le_rfl) le_rfl
       _ = _ := by dsimp only [R,Inv];ring

#print axioms pair_gradient_cap
#print axioms pair_direction
end
end ColdStartV13.VisitFreshPairScore