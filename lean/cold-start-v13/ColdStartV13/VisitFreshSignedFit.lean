import ColdStartV13.VisitFreshOrbitEnergy
import ColdStartV13.VisitFreshGrowthJets
import ColdStartV13.VisitFreshMomentPrices
open Set MeasureTheory ProbabilityTheory Real
open scoped ContDiff NNReal
namespace ColdStartV13.VisitFreshSignedFit
open ColdStartV13.VisitFreshGrowthJets ColdStartV13.VisitFreshOrbitEnergy
open ColdStartV13.VisitFreshAnchoredInterpolation
noncomputable section
private local instance {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    NormedAddCommGroup (F→L[ℝ]G) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    NormedSpace ℝ (F→L[ℝ]G) := ContinuousLinearMap.toNormedSpace

variable {W H : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private local instance : CompleteSpace W := FiniteDimensional.complete ℝ W
omit [InnerProductSpace ℝ H] in
private theorem radial (Γ : Measure W) [IsGaussian Γ] (f : W→H) (hf : Continuous f) (C : ℝ) (_hC : 0≤C)
    (n : ℕ) (he : ∀ z,‖f z‖ ≤ C*(1+‖z‖)^n) :
    MemLp f 2 Γ ∧ (∫ z,‖f z‖^2 ∂Γ) ≤ C^2*∫ z : W,(1+‖z‖)^(n*2) ∂Γ := by
  let R := fun z : W=>(1+‖z‖)^(n*2)
  have hp (z : W) : ‖f z‖^2≤C^2*R z := (pow_le_pow_left₀ (norm_nonneg _) (he z) 2).trans_eq (by dsimp [R];ring)
  have hi := (gaussian_radial_pow Γ (n*2)).const_mul (C^2)
  have hfI : Integrable (fun z=>‖f z‖^2) Γ := hi.mono' (hf.norm.pow 2).aestronglyMeasurable
    (by filter_upwards with z;simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hp z)
  refine ⟨(memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2 hfI,?_⟩
  exact (integral_mono hfI hi hp).trans_eq (integral_const_mul _ _)
/-- From the two genuine same-tape RMS fits alone, with explicit native jet
prices but no separately assumed RMS/tail/mark quantity or error sign. -/
theorem from_fit (Γ : Measure W) [IsGaussian Γ] (V : W→W) (hV : ContDiff ℝ 1 V)
    (Ψ : ℝ→W→W) (h0 : ∀ z,Ψ 0 z=z)
    (hJ : ContinuousOn (fun p : ℝ×W=>Ψ p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ))
    (hprev : ∀ t∈Icc (0:ℝ) 1, Γ.map (Ψ t)=Γ ∧ ContDiff ℝ 1 (Ψ t) ∧
      ∀ z, HasDerivAt (fun u=>Ψ u z) (V (Ψ t z)) t ∧ fderiv ℝ (Ψ t) z (V z)=V (Ψ t z))
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (χ Φ dΦ : W→H)
    (hχ : ContDiff ℝ 1 χ) (hΦ : ContDiff ℝ 2 Φ) (hdΦ : ContDiff ℝ 1 dΦ)
    (P₁ P₂ Pv A B : ℝ) (h1 : ∀ z, ‖fderiv ℝ Φ z‖≤P₁)
    (h2 : ∀ z, ‖fderiv ℝ (fderiv ℝ Φ) z‖≤P₂) (hv : ∀ z, ‖fderiv ℝ dΦ z‖≤Pv)
    (ha : ∀ z, ‖V z‖≤A*(1+‖z‖)) (hb : ∀ z, ‖fderiv ℝ V z‖≤B*(1+‖z‖)) :
    let P := χ ∘ Ψ t
    let dP := fun a=>fderiv ℝ χ (Ψ t a) (V (Ψ t a))
    let D := fun a=>Φ a-P a
    let dD := fun a=>dΦ a-dP a
    let Δ := fun a=>dΦ a-fderiv ℝ Φ a (V a)
    let J := Pv*A+P₁*B*A+P₂*A^2
    MemLp D 2 Γ → MemLp dD 2 Γ → MemLp Δ 2 Γ ∧
      (∫ a, ‖Δ a‖^2 ∂Γ) ≤ (∫ a,‖dD a‖^2 ∂Γ)+
        2*sqrt (∫ a,‖D a‖^2 ∂Γ)*sqrt (J^2*(∫ a : W,(1+‖a‖)^4 ∂Γ)) := by
  intro P dP D dD Δ J hD hdD
  have hv0 := (norm_nonneg _).trans (hv 0)
  have h10 := (norm_nonneg _).trans (h1 0)
  have h20 := (norm_nonneg _).trans (h2 0)
  have hA : 0≤A := by simpa only [norm_zero,add_zero,mul_one] using (norm_nonneg _).trans (ha 0)
  have hB : 0≤B := by simpa only [norm_zero,add_zero,mul_one] using (norm_nonneg _).trans (hb 0)
  have hJ0 : 0≤J := by dsimp [J];positivity
  have hΔ : ContDiff ℝ 1 Δ := hdΦ.sub ((hΦ.fderiv_right (m:=1) (by norm_num)).clm_apply hV)
  have hh (z) : ‖fderiv ℝ Δ z (V z)‖≤J*(1+‖z‖)^2 :=
    directional Φ dΦ V hΦ (hdΦ.differentiable one_ne_zero) (hV.differentiable one_ne_zero) z P₁ P₂ Pv A B
      (h1 z) (h2 z) (hv z) (ha z) (hb z)
  obtain ⟨hR,hRp⟩ := radial Γ (fun z=>fderiv ℝ Δ z (V z))
    ((hΔ.continuous_fderiv one_ne_zero).clm_apply hV.continuous) J hJ0 2 hh
  have hL : LipschitzWith (NNReal.mk Pv hv0) dΦ :=
    lipschitzWith_of_nnnorm_fderiv_le (hdΦ.differentiable one_ne_zero) (fun z=>by exact_mod_cast hv z)
  have hbound (z : W) : ‖Δ z‖≤(‖dΦ 0‖+Pv+P₁*A)*(1+‖z‖)^1 := by
    have h := hL.norm_sub_le z 0
    rw [sub_zero] at h
    have h' := (norm_le_norm_add_norm_sub' (dΦ z) (dΦ 0)).trans (add_le_add_right h _)
    have h'' := ((fderiv ℝ Φ z).le_opNorm _).trans (mul_le_mul (h1 z) (ha z) (norm_nonneg _) h10)
    apply (norm_sub_le _ _).trans ((add_le_add h' h'').trans _)
    change ‖dΦ 0‖+Pv*‖z‖+P₁*(A*(1+‖z‖))≤_
    nlinarith only [hv0,mul_nonneg (norm_nonneg (dΦ 0)) (norm_nonneg z)]
  have hΔ2 := (radial Γ Δ hΔ.continuous _ (by positivity) 1 hbound).1
  have h := (signed Γ V hV Ψ h0 hJ hprev t ht χ Φ dΦ hχ hΦ hdΦ).2.2 hΔ2 hdD hD hR
  have h' := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hRp) (sqrt_nonneg _)))
  let X := ∫ a,‖Δ a‖^2 ∂Γ
  let Y := ∫ a,‖dD a‖^2 ∂Γ
  have hX : 0≤X := integral_nonneg (fun _=>sq_nonneg _)
  have hY : 0≤Y := integral_nonneg (fun _=>sq_nonneg _)
  change X ≤ sqrt X*sqrt Y + sqrt (∫ a, ‖D a‖^2 ∂Γ)*sqrt (J^2*(∫ a : W,(1+‖a‖)^4 ∂Γ)) at h'
  refine ⟨hΔ2,?_⟩
  change X≤Y+_
  nlinarith only [h',sq_nonneg (sqrt X-sqrt Y),sq_sqrt hX,sq_sqrt hY]
#print axioms from_fit
end
end ColdStartV13.VisitFreshSignedFit
