import ColdStartV13.VisitHardCorrectionWindow

namespace ColdStartV13.VisitGeneralMixedSide
open Real MeasureTheory Filter ProbabilityTheory
open ColdStartV13.VisitHardCorrectionWindow (sqrt_budget)

noncomputable section
variable {Side P : Type*} [MeasurableSpace Side] [MeasurableSpace P]

/-- Integrate the original side information. The conditional fourth
moments can be arbitrarily large; only their mean is bounded. The
arbitrary-gain one-observation proof supplies the local linear slack. -/
theorem joint_fourth_side_aggregate (ν : Measure Side) [IsProbabilityMeasure ν]
    (ρ : Measure P) [SFinite ρ]
    (e : Side×P→ℝ) (he : AEStronglyMeasurable e (ν.prod ρ))
    (F G Z : Side→ℝ) (hF : Integrable F ν) (hG : Integrable G ν) (hZ : Integrable Z ν)
    (hF₀ : ∀ᵐ s ∂ν,0≤F s) (hG₀ : ∀ᵐ s ∂ν,0≤G s) (hZ₀ : ∀ᵐ s ∂ν,0≤Z s)
    {C ε M : ℝ} (hC : 0≤C) (hε : 0≤ε) (hM : 0<M)
    (hMean : (∫ s,Z s ∂ν)≤M)
    (hLocal : ∀ᵐ s ∂ν, Integrable (fun p=>e (s,p)) ρ ∧
      (∫ p, |e (s,p)| ∂ρ)≤C*√(F s)*√(G s+ε*(1+Z s/M))) :
    Integrable e (ν.prod ρ) ∧ Integrable (fun p=>∫ s,e (s,p) ∂ν) ρ ∧
      (∫ p, |∫ s,e (s,p) ∂ν| ∂ρ) ≤ C*√(∫ s,F s ∂ν)*√((∫ s,G s ∂ν)+2*ε) := by
  let F' := fun s => C^2*F s
  let G' := fun s => G s+ε*(1+Z s/M)
  have hFI : Integrable F' ν := hF.const_mul (C^2)
  have hGI : Integrable G' ν :=
    hG.add (((integrable_const (1:ℝ)).add (hZ.div_const M)).const_mul ε)
  have hf₀ : ∀ᵐ s ∂ν,0≤F' s := hF₀.mono (fun _ hs => mul_nonneg (sq_nonneg _) hs)
  have hg₀ : ∀ᵐ s ∂ν,0≤G' s := by
    filter_upwards [hG₀,hZ₀] with s hg hz
    dsimp [G']; positivity
  let K := fun s=>√(F' s)*√(G' s)
  have hkM : AEStronglyMeasurable K ν :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hFI.aestronglyMeasurable).mul
      (Real.continuous_sqrt.comp_aestronglyMeasurable hGI.aestronglyMeasurable)
  have hk₀ (s : Side) : 0≤K s := by dsimp [K]; positivity
  have hkEq (s : Side) : K s=C*√(F s)*√(G' s) := by
    unfold K F'
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hC]
  have hkeq (s : Side) : |K s|=K s := abs_of_nonneg (hk₀ s)
  obtain ⟨hkI,hk⟩ := sqrt_budget ν F' G' K hkM hFI hGI hf₀ hg₀
    (ae_of_all _ fun s=>le_of_eq (hkeq s))
  have hK := integral_congr_ae (ae_of_all ν hkeq)
  rw [hK] at hk
  have hDom : ∀ᵐ s ∂ν, (∫ p, ‖e (s,p)‖ ∂ρ)≤K s := by
    filter_upwards [hLocal] with s hs
    rw [hkEq]
    simpa only [Real.norm_eq_abs,G'] using hs.2
  have hInner : AEStronglyMeasurable (fun s=>∫ p,‖e (s,p)‖ ∂ρ) ν :=
    he.norm.integral_prod_right'
  have hMeanI : Integrable (fun s=>∫ p,‖e (s,p)‖ ∂ρ) ν :=
    hkI.mono' hInner (hDom.mono fun s hs =>
      (Real.norm_of_nonneg (integral_nonneg fun _=>norm_nonneg _)).le.trans hs)
  have hE : Integrable e (ν.prod ρ) :=
    (integrable_prod_iff he).2 ⟨hLocal.mono (fun _ s=>s.1),hMeanI⟩
  have hpI : Integrable (fun p=>∫ s,e (s,p) ∂ν) ρ := hE.integral_prod_right
  refine ⟨hE,hpI,?_⟩
  have ha : (∫ p,|∫ s,e (s,p) ∂ν| ∂ρ) ≤ ∫ p,∫ s,‖e (s,p)‖ ∂ν ∂ρ := by
    apply integral_mono hpI.abs hE.norm.integral_prod_right
    intro p
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=ν) (fun s : Side=>e (s,p))
  have hb : (∫ p,∫ s,‖e (s,p)‖ ∂ν ∂ρ) = ∫ s,∫ p,‖e (s,p)‖ ∂ρ ∂ν := by
    rw [←integral_prod_symm _ hE.norm,integral_prod _ hE.norm]
  have hc := integral_mono_ae hMeanI hkI hDom
  have hGcap : (∫ s,G' s ∂ν)≤(∫ s,G s ∂ν)+2*ε := by
    have hN : Integrable (fun s : Side=>1+Z s/M) ν :=
      (integrable_const (1:ℝ)).add (hZ.div_const M)
    have hAdd : (∫ s,G' s ∂ν) = (∫ s,G s ∂ν)+∫ s,ε*(1+Z s/M) ∂ν :=
      integral_add hG (hN.const_mul ε)
    have hPlus : (∫ s,1+Z s/M ∂ν)=(∫ _ : Side,(1:ℝ) ∂ν)+∫ s,Z s/M ∂ν :=
      integral_add (integrable_const (1:ℝ)) (hZ.div_const M)
    rw [hAdd,integral_const_mul,hPlus,integral_const,probReal_univ,one_smul,integral_div]
    have hQ := (div_le_one hM).mpr hMean
    linarith only [mul_le_mul_of_nonneg_left hQ hε]
  unfold F' at hk
  rw [integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hC] at hk
  exact ha.trans (hb.le.trans (hc.trans (hk.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hGcap) (by positivity)))))

/-- Fold the harmless factor 2 from the side average into the polynomial
constant and keep the manuscript's raw ε₀⁴ term unchanged. -/
theorem manuscript_joint_fourth_side (ν : Measure Side) [IsProbabilityMeasure ν]
    (ρ : Measure P) [SFinite ρ]
    (e : Side×P→ℝ) (he : AEStronglyMeasurable e (ν.prod ρ))
    (F G Z : Side→ℝ) (hF : Integrable F ν) (hG : Integrable G ν) (hZ : Integrable Z ν)
    (hF₀ : ∀ᵐ s ∂ν,0≤F s) (hG₀ : ∀ᵐ s ∂ν,0≤G s) (hZ₀ : ∀ᵐ s ∂ν,0≤Z s)
    {C ε M : ℝ} (hC : 0≤C) (hε : 0≤ε) (hM : 0<M)
    (hMean : (∫ s,Z s ∂ν)≤M)
    (hLocal : ∀ᵐ s ∂ν, Integrable (fun p=>e (s,p)) ρ ∧
      (∫ p, |e (s,p)| ∂ρ)≤C*√(F s)*√(G s+ε*(1+Z s/M))) :
    Integrable e (ν.prod ρ) ∧ Integrable (fun p=>∫ s,e (s,p) ∂ν) ρ ∧
      (∫ p, |∫ s,e (s,p) ∂ν| ∂ρ) ≤ (2*C)*√(∫ s,F s ∂ν)*√((∫ s,G s ∂ν)+ε) := by
  obtain ⟨hE,hI,h⟩ := joint_fourth_side_aggregate ν ρ e he F G Z hF hG hZ hF₀ hG₀ hZ₀
    hC hε hM hMean hLocal
  have hG' : 0≤∫ s,G s ∂ν := integral_nonneg_of_ae hG₀
  have hG₂ : (∫ s,G s ∂ν)+2*ε≤2*((∫ s,G s ∂ν)+ε) := by linarith
  have he := Real.sqrt_le_sqrt hG₂
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)] at he
  have hs : √(2:ℝ)≤2 := (Real.sqrt_le_iff).mpr (by norm_num)
  have hstep := he.trans (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _))
  refine ⟨hE,hI,h.trans ((mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq ?_)⟩
  ring

/-- Conditional-law integration for the observable itself: the side
information is retained in the real kernel, not independent of it. The
original joint fourth moment supplies the sole bound on its conditional
fourth moments. -/
theorem manuscript_side_actual_kernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Side) [IsProbabilityMeasure ν] (ρ : Measure P) [SFinite ρ]
    (high : Kernel Side X) [IsMarkovKernel high]
    (low : Kernel (Side×P) Y) [IsMarkovKernel low]
    (F G : Side→ℝ) (hF : Integrable F ν) (hG : Integrable G ν)
    (hF₀ : ∀ᵐ s ∂ν,0≤F s) (hG₀ : ∀ᵐ s ∂ν,0≤G s)
    (z4 : Side×X→ℝ) (hz₀ : ∀ q,0≤z4 q)
    (hzI : Integrable z4 (ν ⊗ₘ high))
    (φ : (Side×P)×Y→ℝ) (hφ : Measurable φ)
    {C ε M : ℝ} (hC : 0≤C) (hε : 0≤ε) (hM : 0<M)
    (hZ : (∫ q,z4 q ∂ν ⊗ₘ high)≤M) :
    let e := fun q : Side×P => ∫ y,φ (q,y) ∂low q
    let Z := fun s : Side => ∫ x,z4 (s,x) ∂high s
    (∀ᵐ s ∂ν, Integrable (fun p=>e (s,p)) ρ ∧
      (∫ p,|e (s,p)| ∂ρ)≤C*√(F s)*√(G s+ε*(1+Z s/M))) →
    Integrable e (ν.prod ρ) ∧ Integrable (fun p=>∫ s,e (s,p) ∂ν) ρ ∧
      (∫ p, |∫ s,e (s,p) ∂ν| ∂ρ)≤(2*C)*√(∫ s,F s ∂ν)*√((∫ s,G s ∂ν)+ε) := by
  intro e Z hLocal
  have he : StronglyMeasurable e := hφ.stronglyMeasurable.integral_kernel_prod_right'
  have hZI : Integrable Z ν := hzI.integral_compProd
  have hZ₀ : ∀ᵐ s ∂ν,0≤Z s := ae_of_all _ fun s=>integral_nonneg fun x=>hz₀ (s,x)
  have hZM : (∫ s,Z s ∂ν)≤M := by
    rw [←Measure.integral_compProd hzI]; exact hZ
  exact manuscript_joint_fourth_side ν ρ e he.aestronglyMeasurable F G Z hF hG hZI
    hF₀ hG₀ hZ₀ hC hε hM hZM hLocal

#print axioms joint_fourth_side_aggregate
#print axioms manuscript_joint_fourth_side
#print axioms manuscript_side_actual_kernel
end
end ColdStartV13.VisitGeneralMixedSide
