import ColdStartV13.VisitActualWeightedPrecision
import ColdStartV13.VisitHardCorrectionWindow
import ColdStartV13.VisitManuscriptOneObservation
namespace ColdStartV13.VisitMixedBracketAverage
open MeasureTheory Set Real Filter
open ColdStartV13.VisitActualWeightedPrecision ColdStartV13.VisitPrecisionAverage
open ColdStartV13.OuterTableColumns ColdStartV13.VisitHardCorrectionWindow
open scoped ENNReal
noncomputable section

/-- Two-term Cauchy–Schwarz keeps the two terminal losses separate rather than
replacing one of the source second moments by an unrelated constant. -/
theorem combine_sqrt {A B C D : ℝ} (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (hD : 0≤D) :
    √A*√B+√C*√D ≤ √(A+C)*√(B+D) := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  rw [add_sq,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB,Real.sq_sqrt hC,Real.sq_sqrt hD,
    Real.sq_sqrt (add_nonneg hA hC),Real.sq_sqrt (add_nonneg hB hD)]
  have hh := sq_nonneg (√A*√D-√B*√C)
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB,Real.sq_sqrt hC,Real.sq_sqrt hD] at hh
  nlinarith only [hh]

set_option maxHeartbeats 450000 in
theorem shifted_mixed_bracket (Q F G : ℝ→ℝ) (hq : Measurable Q) (hf : Measurable F) (hg : Measurable G)
    (hq0 : ∀p,0≤Q p) (hf0 : ∀p,0≤F p) (hg0 : ∀p,0≤G p)
    (L : ℕ) (hL : 1≤L) {C BF BG : ℝ} (hC : 0≤C) (hBF : 0≤BF) (hBG : 0≤BG)
    (hFI : Integrable F (bracketMeasure L)) (hGI : Integrable G (bracketMeasure L))
    (hwin : ∀j : ℕ, j<100*L → ∀v∈Icc (10+(j:ℝ)+2) (10+(j:ℝ)+3),
      IntegrableOn Q (Icc (10+(j:ℝ)) (10+(j:ℝ)+1)) ∧
      (∫ p in Icc (10+(j:ℝ)) (10+(j:ℝ)+1), Q p) ≤ C*√(F v)*√(G v))
    (hend : ∀v∈Ioc (endPoint L) (endPoint L+2), F v≤BF ∧ G v≤BG) :
    let ρ := bracketMeasure L
    let δ := 2*exp (1-100*(L:ℝ))
    Integrable Q ρ ∧ (∫p,Q p ∂ρ) ≤ C*exp 3*√((∫p,F p ∂ρ)+δ*BF)*√((∫p,G p ∂ρ)+δ*BG) := by
  intro ρ δ
  let K := fun p => √(F p)*√(G p)
  have hkm : Measurable K := hf.sqrt.mul hg.sqrt
  have hk0 (p : ℝ) : 0≤K p := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  obtain ⟨hKI,hKPrice⟩ := sqrt_budget ρ F G K hkm.aestronglyMeasurable hFI hGI
    (ae_of_all _ hf0) (ae_of_all _ hg0) (ae_of_all _ (fun p => (abs_of_nonneg (hk0 p)).le))
  simp_rw [abs_of_nonneg (hk0 _)] at hKPrice
  let W := fun p => ENNReal.ofReal (Q p)
  let U := fun p => ENNReal.ofReal (K p)
  have hwin' (j : ℕ) (hj : j<100*L) (v : ℝ) (hv : v∈Ioc (10+(j:ℝ)+2) (10+(j:ℝ)+3)) :
      (∫⁻p in Ioc (10+(j:ℝ)) (10+(j:ℝ)+1), W p)≤ENNReal.ofReal C*U v := by
    obtain ⟨hi,hp⟩ := hwin j hj v ⟨hv.1.le,hv.2⟩
    rw [restrict_Ioc_eq_restrict_Icc]
    change (∫⁻p in Icc _ _, ENNReal.ofReal (Q p)) ≤ ENNReal.ofReal C*ENNReal.ofReal (K v)
    rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hq0),←ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hp.trans_eq (mul_assoc _ _ _))
  have hb := shifted_precision_bracket_price W U hq.ennreal_ofReal hkm.ennreal_ofReal L hL
    (ENNReal.ofReal C) (ENNReal.ofReal (√BF*√BG)) hwin' (fun v hv => ENNReal.ofReal_le_ofReal
      (mul_le_mul (Real.sqrt_le_sqrt (hend v hv).1) (Real.sqrt_le_sqrt (hend v hv).2) (sqrt_nonneg _) (sqrt_nonneg _)))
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
end ColdStartV13.VisitMixedBracketAverage
#print axioms ColdStartV13.VisitMixedBracketAverage.shifted_mixed_bracket

