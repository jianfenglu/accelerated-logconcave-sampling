import ColdStartV13.VisitMixedBracketAverage
namespace ColdStartV13.VisitMixedBracketTail
open MeasureTheory Set Real Filter
open ColdStartV13.VisitMixedBracketAverage ColdStartV13.VisitPrecisionAverage
open ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section

theorem bracket_probability {L : ℝ} (hL : 1≤L) : IsProbabilityMeasure (bracketMeasure L) := by
  let P := endPoint L
  have hP : 10≤P := by dsimp [P,endPoint]; linarith
  have hN := normalization_pos hL
  let f := fun p : ℝ => exp (-p)/normalization L
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hi : IntegrableOn f (Ioc 10 P) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hP).mp (hf.intervalIntegrable 10 P)
  constructor
  rw [bracketMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change (∫⁻p in Ioc 10 P, ENNReal.ofReal (f p))=1
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun p => div_nonneg (exp_nonneg _) hN.le))]
  rw [←intervalIntegral.integral_of_le hP]
  unfold f
  rw [intervalIntegral.integral_div,show (∫p in (10:ℝ)..P, exp (-p))=normalization L from rfl,div_self hN.ne',ENNReal.ofReal_one]

theorem shifted_loss {L S B : ℝ} (hL : 1≤L) (hS : 0≤S)
    (hB : B≤(2:ℝ)^(20*L)*S) :
    (2*exp (1-100*L))*B ≤ (2:ℝ)^(-4*L)*S := by
  refine (mul_le_mul_of_nonneg_left hB (by positivity)).trans ?_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hS
  have h2 : (2:ℝ)≤exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hlog : log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (exp 1*exp (1-100*L))*exp (log 2*(20*L)) := by gcongr
    _ = exp (1+(1-100*L)+log 2*(20*L)) := by rw [exp_add,exp_add]
    _ ≤ _ := by apply exp_le_exp.mpr; nlinarith [mul_le_mul_of_nonneg_right hlog (by linarith : 0≤L)]

/- The manuscript choice ε₀=2^-L absorbs the terminal p∈(p★,p★+2]
loss at both square roots. The constant factor 2 is absolute. -/
set_option maxHeartbeats 450000 in
theorem multest (Q F G : ℝ→ℝ) (hq : Measurable Q) (hf : Measurable F) (hg : Measurable G)
    (hq0 : ∀p,0≤Q p) (hf0 : ∀p,0≤F p) (hg0 : ∀p,0≤G p)
    (L : ℕ) (hL : 1≤L) {C S : ℝ} (hC : 0≤C) (hS : 1≤S)
    (hFI : Integrable F (bracketMeasure L)) (hGI : Integrable G (bracketMeasure L)) :
    let ε := (2:ℝ)^(-4*(L:ℝ))
    let iStar := ε*S
    let P := endPoint L
    (∀j : ℕ, j<100*L → ∀v∈Icc (10+(j:ℝ)+2) (10+(j:ℝ)+3),
      IntegrableOn Q (Icc (10+(j:ℝ)) (10+(j:ℝ)+1)) ∧
      (∫ p in Icc (10+(j:ℝ)) (10+(j:ℝ)+1), Q p) ≤ C*√(F v)*√(G v+ε)) →
    (∀v∈Ioc P (P+2), F v≤(2:ℝ)^(20*(L:ℝ))*S ∧ G v+ε≤(2:ℝ)^(20*(L:ℝ))*S) →
    Integrable Q (bracketMeasure L) ∧ (∫p,Q p ∂bracketMeasure L) ≤
      (2*C*exp 3)*√((∫p,F p ∂bracketMeasure L)+iStar)*√((∫p,G p ∂bracketMeasure L)+iStar) := by
  intro ε iStar P hW hEnd
  have hLR : 1≤(L:ℝ) := by exact_mod_cast hL
  have : IsProbabilityMeasure (bracketMeasure L) := bracket_probability hLR
  have hε : 0≤ε := by dsimp [ε]; positivity
  have hs : 0≤S := by linarith
  let B := (2:ℝ)^(20*(L:ℝ))*S
  have hB : 0≤B := by dsimp [B]; positivity
  obtain ⟨hi,hb⟩ := shifted_mixed_bracket Q F (fun v => G v+ε) hq hf (hg.add measurable_const)
    hq0 hf0 (fun p => add_nonneg (hg0 p) hε) L hL hC hB hB hFI (hGI.add (integrable_const ε)) hW hEnd
  have hδ := shifted_loss hLR hs (le_refl B)
  change (2*exp (1-100*(L:ℝ)))*B≤ iStar at hδ
  have hiS : ε≤ iStar := le_mul_of_one_le_right hε hS
  have hh : (∫p, G p+ε ∂bracketMeasure L)=(∫p,G p ∂bracketMeasure L)+ε := by
    rw [integral_add hGI (integrable_const ε),integral_const,probReal_univ,one_smul]
  rw [hh] at hb
  have hG0 : 0≤∫p,G p ∂bracketMeasure L := integral_nonneg fun p => hg0 p
  have hsi : 0≤ iStar := mul_nonneg hε hs
  let T := (∫p,G p ∂bracketMeasure L)+iStar
  have hT : 0≤T := add_nonneg hG0 hsi
  have hq' : (∫p,G p ∂bracketMeasure L)+ε+(2*exp (1-100*(L:ℝ)))*B ≤ 4*T := by dsimp [T]; linarith
  refine ⟨hi, hb.trans ?_⟩
  calc
    _ ≤ C*exp 3*√((∫p,F p ∂bracketMeasure L)+iStar)*√(4*T) := by gcongr
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show √(4:ℝ)=2 by rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]]; dsimp [T]; ring
end
end ColdStartV13.VisitMixedBracketTail
#print axioms ColdStartV13.VisitMixedBracketTail.bracket_probability
#print axioms ColdStartV13.VisitMixedBracketTail.multest

