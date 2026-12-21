import ColdStartV13.V0808DirectT4ClockCanonicalPhase
import ColdStartV13.VisitGainTimeHilbertUnitLogJets
import ColdStartV13.VisitFreshThirdCalculus

/-! Third derivatives of the native phase score, from the uniform fourth
unit-heat log jet and the exact canonical likelihood. -/
namespace ColdStartV13.V0808DirectT4ClockPhaseThird
open MeasureTheory Set InnerProductSpace ContinuousLinearMap
open scoped ContDiff
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.HeatEquation (density)
open ColdStartV13.V0808CanonicalOldLikelihood (canonical noise whiteLinear)
open ColdStartV13.V0808MixedLowerNativePhaseWindow (latentPrior latent_prob shared_ball floorNoise floor_pos whitener_bound)
open ColdStartV13.VisitFreshThirdCalculus (third_linear_zero)
open private pre_norm from ColdStartV13.V0808DirectT4ClockCanonicalPhase
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "P" => Joint X
local notation "S" => X×X

private theorem score_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E→ℝ} {C : ℝ} (hL : ContDiff ℝ ω L)
    (hJets : ∀ j : ℕ,1≤j→j≤4→∀ y : E,
      ‖iteratedFDeriv ℝ j L y‖≤C*(1+‖y‖)^13) :
    ContDiff ℝ 3 (fderiv ℝ L) ∧ ∀ j : ℕ,j≤3→∀ y : E,
      ‖iteratedFDeriv ℝ j (fderiv ℝ L) y‖≤C*(1+‖y‖)^13 := by
  refine ⟨(hL.of_le (by simp : (4:ℕ∞ω)≤ω)).fderiv_right (m:=3) (by norm_num),?_⟩
  intro j hj y
  rw [norm_iteratedFDeriv_fderiv]
  exact hJets (j+1) (by omega) (by omega) y

private theorem transport_bounds {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (W : E→L[ℝ]E) (A : U→L[ℝ]U) (F : E→U)
    {C K : ℝ} (hC : 0≤C) (hK : 1≤K)
    (hW : ‖W‖≤K) (hA : ‖A‖≤K) (hF : ContDiff ℝ 3 F)
    (hG : ∀ j : ℕ,j≤3→∀ y : E, ‖iteratedFDeriv ℝ j F y‖≤C*(1+‖y‖)^13) :
    ContDiff ℝ 3 (A ∘ F ∘ W) ∧ ∀ j : ℕ,j≤3→∀ y : E,
      ‖iteratedFDeriv ℝ j (A ∘ F ∘ W) y‖≤C*K^17*(1+‖y‖)^13 := by
  have hMid : ContDiff ℝ 3 (F ∘ W) := hF.comp W.contDiff
  refine ⟨A.contDiff.comp hMid,?_⟩
  intro j hj y
  have hJ : (j:ℕ∞ω)≤3 := by exact_mod_cast hj
  have hk : 0≤K := zero_le_one.trans hK
  have hNorm : ‖W y‖≤K*‖y‖ :=
    (W.le_opNorm y).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg y))
  have hW₁ : 1+‖W y‖≤K*(1+‖y‖) := by nlinarith only [hK,hNorm]
  have hPow : ‖W‖^j≤K^3 :=
    (pow_le_pow_left₀ (norm_nonneg W) hW j).trans (pow_le_pow_right₀ hK hj)
  have hG₀ : ‖iteratedFDeriv ℝ j F (W y)‖≤C*(K*(1+‖y‖))^13 :=
    (hG j hj (W y)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hW₁ 13) hC)
  have h₀ : ‖iteratedFDeriv ℝ j (F ∘ W) y‖≤(C*(K*(1+‖y‖))^13)*K^3 := by
    rw [W.iteratedFDeriv_comp_right hF y hJ]
    refine ((iteratedFDeriv ℝ j F (W y)).norm_compContinuousLinearMap_le
      (fun _ : Fin j=>W)).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul hG₀ hPow (by positivity) (by positivity)
  have hZ : ‖iteratedFDeriv ℝ j (A ∘ (F ∘ W)) y‖≤
      ‖A‖*‖iteratedFDeriv ℝ j (F ∘ W) y‖ :=
    A.norm_iteratedFDeriv_comp_left (x:=y) hMid.contDiffAt hJ
  exact hZ.trans ((mul_le_mul hA h₀ (by positivity) hk).trans_eq (by rw [mul_pow]; ring))

private theorem linear_bounds {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (T : E→L[ℝ]U) (j : ℕ) (hj : j≤3) (y : E) :
    ‖iteratedFDeriv ℝ j (⇑T) y‖≤‖T‖*(1+‖y‖)^13 := by
  have hBase : 1≤1+‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have hFirst : fderiv ℝ (⇑T)=fun _=>T := funext fun _=>T.fderiv
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    exact (T.le_opNorm y).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left zero_le_one).trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hBase (show 1≤13 by omega))) (norm_nonneg T))
  · rw [norm_iteratedFDeriv_one,T.fderiv]
    exact le_mul_of_one_le_right (norm_nonneg T) (one_le_pow₀ hBase)
  · rw [←norm_iteratedFDeriv_fderiv (n:=1),hFirst,iteratedFDeriv_succ_const 0 T,Pi.zero_apply,norm_zero]
    positivity
  · rw [third_linear_zero,norm_zero]
    positivity

private theorem add_linear_bounds {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (H : E→U) (T : E→L[ℝ]U) {D : ℝ} (hH : ContDiff ℝ 3 H)
    (hPrice : ∀ j : ℕ,j≤3→∀ y : E,‖iteratedFDeriv ℝ j H y‖≤D*(1+‖y‖)^13) :
    ContDiff ℝ 3 (H+⇑T) ∧ ∀ j : ℕ,j≤3→∀ y : E,
      ‖iteratedFDeriv ℝ j (H+⇑T) y‖≤(D+‖T‖)*(1+‖y‖)^13 := by
  refine ⟨hH.add T.contDiff,?_⟩
  intro j hj y
  have hJ : (j:ℕ∞ω)≤3 := by exact_mod_cast hj
  have hHD : ContDiffAt ℝ j H y := (hH.of_le hJ).contDiffAt
  have hTD : ContDiffAt ℝ j (⇑T) y := T.contDiff.contDiffAt
  rw [iteratedFDeriv_add_apply hHD hTD,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hPrice j hj y) (linear_bounds T j hj y))

/-- The old unit-temperature phase, with exactly the scheduled prior
and canonical whitener. All four score-jet orders use the same C. -/
theorem actual (μ : Measure S) [IsProbabilityMeasure μ] {b ξ : ℝ}
    (hb : 0<b) (hξ : 0<ξ) :
    ∃ B : ℝ,0≤B ∧ ∀ p≥10,
      let g := fderiv ℝ (fun y : P=>Real.log (canonical μ b ξ p y))
      ContDiff ℝ 3 g ∧ ∀ j : ℕ,j≤3→∀ y : P,
        ‖iteratedFDeriv ℝ j g y‖≤B*(1+‖y‖)^13 := by
  obtain ⟨R,m,hR,hm,hBalls⟩ := shared_ball μ b hξ
  obtain ⟨C,hC,hHeat⟩ := VisitGainTimeHilbertUnitLogJets.actual (E:=P) 4 hR hm
  let K := 1+(|b⁻¹|+(floorNoise ξ)⁻¹)
  have hK : 1≤K := le_add_of_nonneg_right (add_nonneg (abs_nonneg _) (inv_nonneg.mpr (floor_pos hξ).le))
  have hC₀ : 0≤C := zero_le_one.trans hC
  have hK₀ : 0≤K := zero_le_one.trans hK
  let T : P→L[ℝ](P→L[ℝ]ℝ) := innerSL ℝ
  refine ⟨C*K^17+‖T‖,add_nonneg (mul_nonneg hC₀ (pow_nonneg hK₀ _)) (norm_nonneg T),?_⟩
  intro p hp
  let ν := latentPrior μ b ξ p
  let : IsProbabilityMeasure ν := latent_prob μ b ξ p
  let W : P→L[ℝ]P := whiteLinear (d:=d) b (noise ξ p)⁻¹
  let A : (P→L[ℝ]ℝ)→L[ℝ](P→L[ℝ]ℝ) := (compL ℝ P P ℝ).flip W
  let L : P→ℝ := fun y=>Real.log (density ν 1 y)
  let F : P→(P→L[ℝ]ℝ) := fderiv ℝ L
  let g : P→(P→L[ℝ]ℝ) := fderiv ℝ (fun y : P=>Real.log (canonical μ b ξ p y))
  change ContDiff ℝ 3 g ∧ ∀ j : ℕ,j≤3→∀ y : P,
    ‖iteratedFDeriv ℝ j g y‖≤(C*K^17+‖T‖)*(1+‖y‖)^13
  have hL : ContDiff ℝ ω L ∧ ∀ j : ℕ,1≤j→j≤4→∀ y : P,
      ‖iteratedFDeriv ℝ j L y‖≤C*(1+‖y‖)^13 :=
    hHeat ν (hBalls p hp)
  obtain ⟨hF,hFPrice⟩ := score_bounds hL.1 hL.2
  have hW : ‖W‖≤K :=
    (whitener_bound b hξ hp).trans (le_add_of_nonneg_left zero_le_one)
  have hA : ‖A‖≤K := (pre_norm W).trans hW
  obtain ⟨hH,hHPrice⟩ := transport_bounds W A F hC₀ hK hW hA hF hFPrice
  have hEq : g = (A ∘ F ∘ W)+⇑T :=
    V0808DirectT4ClockCanonicalPhase.canonical_score μ hb hξ hp
  rw [hEq]
  exact add_linear_bounds (A ∘ F ∘ W) T hH hHPrice

end
end ColdStartV13.V0808DirectT4ClockPhaseThird
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockPhaseThird.actual
