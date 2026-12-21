import ColdStartV13.V0808GainIntegralPrecisionTail
import ColdStartV13.V0808GainPrecisionWindows

/-! The original shifted precision bracket with exact integrated tail prices. -/
namespace ColdStartV13.V0808GainIntegralMixedWindow
open MeasureTheory Set Real Filter ProbabilityTheory
open ColdStartV13.VisitActualWeightedPrecision ColdStartV13.VisitPrecisionAverage
open ColdStartV13.OuterTableColumns ColdStartV13.V0808GainPrecisionWindows
open scoped ENNReal
noncomputable section

private theorem sqrt_product {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (F G : A→ℝ) (mF : Measurable F) (mG : Measurable G)
    (nF : ∀x,0≤F x) (nG : ∀x,0≤G x) (iF : Integrable F μ) (iG : Integrable G μ) :
    Integrable (fun x=>√(F x)*√(G x)) μ ∧
      (∫x,√(F x)*√(G x) ∂μ)≤√(∫x,F x ∂μ)*√(∫x,G x ∂μ) := by
  let U := fun x=>√(F x)
  let V := fun x=>√(G x)
  have hU (x : A) : 0≤U x := Real.sqrt_nonneg _
  have hV (x : A) : 0≤V x := Real.sqrt_nonneg _
  have huSq (x : A) : (U x)^2=F x := Real.sq_sqrt (nF x)
  have hvSq (x : A) : (V x)^2=G x := Real.sq_sqrt (nG x)
  have mU : Measurable U := mF.sqrt
  have mV : Measurable V := mG.sqrt
  have huEq : (fun x : A=>(U x)^2)=F := funext huSq
  have hvEq : (fun x : A=>(V x)^2)=G := funext hvSq
  have iuSq : Integrable (fun x : A=>(U x)^2) μ := huEq.symm ▸ iF
  have ivSq : Integrable (fun x : A=>(V x)^2) μ := hvEq.symm ▸ iG
  have iU : MemLp U 2 μ :=
    (memLp_two_iff_integrable_sq mU.aestronglyMeasurable).2 iuSq
  have iV : MemLp V 2 μ :=
    (memLp_two_iff_integrable_sq mV.aestronglyMeasurable).2 ivSq
  have hpq : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) hpq (ae_of_all _ hU) (ae_of_all _ hV)
    (by simpa using iU) (by simpa using iV)
  exact ⟨iU.integrable_mul iV,by
    simpa only [Real.rpow_two,huSq,hvSq,←Real.sqrt_eq_rpow] using hCS⟩

set_option maxHeartbeats 450000 in
theorem shifted_mixed_bracket_integral_tail (Q F G : ℝ→ℝ) (hq : Measurable Q) (hf : Measurable F) (hg : Measurable G)
    (hq0 : ∀p,0≤Q p) (hf0 : ∀p,0≤F p) (hg0 : ∀p,0≤G p)
    (L : ℕ) (hL : 1≤L) {C BF BG : ℝ} (hC : 0≤C) (hBF : 0≤BF) (hBG : 0≤BG)
    (hFI : Integrable F (bracketMeasure L)) (hGI : Integrable G (bracketMeasure L))
    (hwin : ∀j : ℕ, j<100*L → ∀v∈Icc (10+(j:ℝ)+2) (10+(j:ℝ)+3),
      IntegrableOn Q (Icc (10+(j:ℝ)) (10+(j:ℝ)+1)) ∧
      (∫ p in Icc (10+(j:ℝ)) (10+(j:ℝ)+1), Q p) ≤ C*√(F v)*√(G v))
    (hend :
      IntegrableOn F (Ioc (endPoint L) (endPoint L+2)) ∧
      IntegrableOn G (Ioc (endPoint L) (endPoint L+2)) ∧
      (∫ p in Ioc (endPoint L) (endPoint L+2), F p) ≤ 2*BF ∧
      (∫ p in Ioc (endPoint L) (endPoint L+2), G p) ≤ 2*BG) :
    let ρ := bracketMeasure L
    let δ := 2*exp (1-100*(L:ℝ))
    Integrable Q ρ ∧ (∫p,Q p ∂ρ) ≤ C*exp 3*√((∫p,F p ∂ρ)+δ*BF)*√((∫p,G p ∂ρ)+δ*BG) := by
  intro ρ δ
  let K := fun p => √(F p)*√(G p)
  have hkm : Measurable K := hf.sqrt.mul hg.sqrt
  have hk0 (p : ℝ) : 0≤K p := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  obtain ⟨hKI,hKPrice⟩ := sqrt_product ρ F G hf hg hf0 hg0 hFI hGI
  let W := fun p => ENNReal.ofReal (Q p)
  let U := fun p => ENNReal.ofReal (K p)
  have hwin' (j : ℕ) (hj : j<100*L) (v : ℝ) (hv : v∈Ioc (10+(j:ℝ)+2) (10+(j:ℝ)+3)) :
      (∫⁻p in Ioc (10+(j:ℝ)) (10+(j:ℝ)+1), W p)≤ENNReal.ofReal C*U v := by
    obtain ⟨hi,hp⟩ := hwin j hj v ⟨hv.1.le,hv.2⟩
    rw [restrict_Ioc_eq_restrict_Icc]
    change (∫⁻p in Icc _ _, ENNReal.ofReal (Q p)) ≤ ENNReal.ofReal C*ENNReal.ofReal (K v)
    rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hq0),←ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hp.trans_eq (mul_assoc _ _ _))
  let Uend := Ioc (endPoint L) (endPoint L+2)
  obtain ⟨htKI,htCS⟩ := sqrt_product (volume.restrict Uend) F G hf hg hf0 hg0 hend.1 hend.2.1
  have htSq : √(2*BF)*√(2*BG) = 2*(√BF*√BG) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ = (√(2:ℝ)*√(2:ℝ))*(√BF*√BG) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have htReal : (∫ p in Uend,K p) ≤ 2*(√BF*√BG) :=
    htCS.trans ((mul_le_mul (Real.sqrt_le_sqrt hend.2.2.1)
      (Real.sqrt_le_sqrt hend.2.2.2) (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq htSq)
  have htENN : (∫⁻ p in Uend,U p) ≤ 2*ENNReal.ofReal (√BF*√BG) := by
    change (∫⁻ p in Uend, ENNReal.ofReal (K p)) ≤ _
    rw [←ofReal_integral_eq_lintegral_ofReal htKI (ae_of_all _ hk0),
      ←ENNReal.ofReal_ofNat, ←ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal htReal
  have hb := shifted_precision_bracket_integral_tail W U hq.ennreal_ofReal hkm.ennreal_ofReal L hL
    (ENNReal.ofReal C) (ENNReal.ofReal (√BF*√BG)) hwin' htENN
  change (∫⁻p,ENNReal.ofReal (Q p) ∂ρ) ≤ ENNReal.ofReal C * ENNReal.ofReal (exp 3) *
    ((∫⁻p,ENNReal.ofReal (K p) ∂ρ)+ENNReal.ofReal δ * ENNReal.ofReal (√BF*√BG)) at hb
  have hd : 0≤δ := by dsimp [δ]; positivity
  have hKi : 0≤∫p,K p ∂ρ := integral_nonneg hk0
  rw [←ofReal_integral_eq_lintegral_ofReal hKI (ae_of_all _ hk0),←ENNReal.ofReal_mul hC,
    ←ENNReal.ofReal_mul hd,←ENNReal.ofReal_add hKi (by positivity),←ENNReal.ofReal_mul (by positivity)] at hb
  have hQI : Integrable Q ρ :=
    ⟨hq.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hq0)).2 (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hQI (ae_of_all _ hq0)] at hb
  have hb' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤(C*exp 3)*((∫p,K p ∂ρ)+δ*(√BF*√BG)))).mp hb
  have hF0 : 0≤∫p,F p ∂ρ := integral_nonneg fun p => hf0 p
  have hG0 : 0≤∫p,G p ∂ρ := integral_nonneg fun p => hg0 p
  have hroot : δ*(√BF*√BG) = √(δ*BF)*√(δ*BG) := by
    rw [Real.sqrt_mul hd,Real.sqrt_mul hd]
    calc
      δ*(√BF*√BG) = (√δ*√δ)*(√BF*√BG) := by rw [Real.mul_self_sqrt hd]
      _ = _ := by ring
  refine ⟨hQI,hb'.trans ?_⟩
  rw [hroot,mul_assoc (C*exp 3)]
  have hcc := combine_sqrt (A:=∫p,F p ∂ρ) (B:=∫p,G p ∂ρ) (C:=δ*BF) (D:=δ*BG)
    hF0 hG0 (mul_nonneg hd hBF) (mul_nonneg hd hBG)
  exact mul_le_mul_of_nonneg_left ((add_le_add hKPrice (le_refl _)).trans hcc) (by positivity)

end
end ColdStartV13.V0808GainIntegralMixedWindow
#assert_standard_axioms ColdStartV13.V0808GainIntegralMixedWindow.shifted_mixed_bracket_integral_tail
