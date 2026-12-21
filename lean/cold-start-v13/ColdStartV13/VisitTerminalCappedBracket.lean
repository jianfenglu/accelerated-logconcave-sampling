import ColdStartV13.VisitMixedBracketTail
namespace ColdStartV13.VisitTerminalCappedBracket
open MeasureTheory Set Real
open ColdStartV13.VisitPrecisionAverage ColdStartV13.OuterTableColumns
noncomputable section
def cut (h : ℝ) (Q : ℝ→ℝ) (p : ℝ) := if p≤1/h then Q p else 0
theorem cut_meas {Q : ℝ→ℝ} (h : ℝ) (hQ : Measurable Q) : Measurable (cut h Q) :=
  hQ.piecewise measurableSet_Iic measurable_const
theorem padded {a h v : ℝ} (hh : 0<h) (hh₁ : h≤1/10) (ha : a≤1/h)
    (hv : v∈Icc (a+2) (a+3)) : h*(v+2)≤3/2 := by
  have h₀ := (le_div_iff₀ hh).1 ha
  have h₁ := mul_le_mul_of_nonneg_left hv.2 hh.le
  nlinarith only [h₀,h₁,hh₁]
/-- Apply a true full [a+2,a+3] upper cost window while paying only lower p≤1/h.
Only live lower windows need the analytic one-observation inequality. -/
theorem actual (Q F G : ℝ→ℝ) (hq : Measurable Q) (hf : Measurable F) (hg : Measurable G)
    (hq0 : ∀p,0≤Q p) (hf0 : ∀p,0≤F p) (hg0 : ∀p,0≤G p)
    (L : ℕ) (hL : 1≤L) {C S h : ℝ} (hC : 0≤C) (hS : 1≤S) (hh : 0<h) (hh₁ : h≤1/10)
    (hFI : Integrable F (bracketMeasure L)) (hGI : Integrable G (bracketMeasure L)) :
    let ε := (2:ℝ)^(-4*(L:ℝ))
    let iStar := ε*S
    (∀ j : ℕ, j<100*L → let a := 10+(j:ℝ)
      a≤1/h → ∀v∈Icc (a+2) (a+3), h*(v+2)≤3/2 →
      IntegrableOn Q (Icc a (a+1)) ∧
      (∫ p in Icc a (a+1), Q p)≤ C*√(F v)*√(G v+ε)) →
    (∀v∈Ioc (endPoint L) (endPoint L+2),F v≤(2:ℝ)^(20*(L:ℝ))*S ∧ G v+ε≤(2:ℝ)^(20*(L:ℝ))*S) →
    Integrable (cut h Q) (bracketMeasure L) ∧
    (∫p,cut h Q p ∂bracketMeasure L) ≤ (2*C*exp 3)*√((∫p,F p ∂bracketMeasure L)+iStar)*√((∫p,G p ∂bracketMeasure L)+iStar) := by
  intro ε iStar hw hEnd
  have hc (p : ℝ) : 0≤cut h Q p := by unfold cut; split <;> simp_all
  apply VisitMixedBracketTail.multest (cut h Q) F G (cut_meas h hq) hf hg hc hf0 hg0 L hL hC hS hFI hGI _ hEnd
  intro j hj v hv
  let a : ℝ := 10+j
  change IntegrableOn (cut h Q) (Icc a (a+1)) ∧ _ 
  by_cases ha : a≤1/h
  · obtain ⟨hI,hB⟩ := hw j hj ha v hv (padded hh hh₁ ha hv)
    have hIc : IntegrableOn (cut h Q) (Icc a (a+1)) := hI.indicator measurableSet_Iic
    refine ⟨hIc,?_⟩
    apply LE.le.trans _ hB
    apply setIntegral_mono_on hIc hI measurableSet_Icc
    intro p _
    unfold cut
    split
    · rfl
    · exact hq0 _
  · have hEq : EqOn (cut h Q) (fun _=>0) (Icc a (a+1)) := by
      intro p hp
      unfold cut
      split
      · linarith [hp.1]
      · rfl
    refine ⟨integrableOn_zero.congr_fun hEq.symm measurableSet_Icc,?_⟩
    rw [setIntegral_congr_fun measurableSet_Icc hEq]
    simp only [integral_zero]
    positivity
end
end ColdStartV13.VisitTerminalCappedBracket
#print axioms ColdStartV13.VisitTerminalCappedBracket.actual
