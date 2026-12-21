import ColdStartV13.V0808DirectT4ClockLowerNativeGrowth
import ColdStartV13.V0808DirectT4ClockPhaseThird
import ColdStartV13.V0808DirectT4ClockInverseThird

/-! A C³ bound only for the original passive-spare momentum score.
The chart is differentiated three times, not four: its determinant
and Gaussian spare factors cancel before differentiating (real_spare_score). -/
namespace ColdStartV13.V0808DirectT4ClockSpareThird
open MeasureTheory Set ContinuousLinearMap
open scoped NNReal ContDiff
open ColdStartV13.VisitArrayConditioning (Space lift lift_isometry)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.ScheduledComparisonLaw (length length_pos)
open ColdStartV13.SourceScheduledFisher (scheduledPreNoise)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (restore rootLift)
open ColdStartV13.V0808MixedT4NativeQ (w f)
open ColdStartV13.V0808DirectT4ClockLowerRead (physical spare col read_norm)
open ColdStartV13.V0808DirectT4ClockLowerScoreCore (pull pull_norm)
open ColdStartV13.V0808DirectT4ClockLowerNativeGrowth (ℓ real_spare_score)
open ColdStartV13.VisitFreshThirdCalculus (second_norm third_norm)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "P" => Joint X
local notation "S" => X×X

private theorem read_third (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (b : D.Erased) :
    ∃ K : ℝ,1≤K ∧ ∀ p≥10,
      let R := physical E D.spare (col D p) b
      let J := spare (d:=d) D.spare (col D p)
      ContDiff ℝ 3 R ∧ ‖J‖≤K ∧ ∀ z,
        ‖R z‖≤K*(1+‖z‖) ∧
        ∀ j : ℕ,1≤j→j≤3→‖iteratedFDeriv ℝ j R z‖≤K := by
  obtain ⟨hE,_,L,hL⟩ := V0808DirectT4ClockInverseThird.chart D.C ht D.root E he
  obtain ⟨K,hK,hR⟩ := V0808DirectT4ClockLowerRead.actual D ht E he b
  let A := D.Erased
  let T : S→L[ℝ]D.Ambient := (fst ℝ X X).prod ((rootLift D.spare).comp (snd ℝ X X))
  let u : D.Ambient := (0,b)
  let R₀ := fun y : D.Ambient=>E.symm (u+y)
  have hR₀ : ContDiff ℝ 3 R₀ := hE.comp (contDiff_const.add contDiff_id)
  let B : ℝ := 1+K+2*(L:ℝ)*‖T‖^3
  refine ⟨B,by dsimp [B]; linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) L.coe_nonneg) (pow_nonneg (norm_nonneg T) 3)],
    fun p hp=>?_⟩
  let Q := readL (d:=d) (col D p)
  let R := physical E D.spare (col D p) b
  let J := spare (d:=d) D.spare (col D p)
  have hQ : ‖Q‖≤2 := read_norm _ (VisitActualMixedArrayDensity.actual_mixed_observed_isometry
    D.H D.nw D.C.p1 D.g₁ D.g₂ D.reduction (fun i=>(D.reduction_bounds i).1)
    (fun i=>(D.reduction_bounds i).2) hp)
  obtain ⟨_,hSp,hPay⟩ := hR p hp
  have hKB : K≤B := by dsimp [B]; linarith only [show 0≤2*(L:ℝ)*‖T‖^3 by positivity]
  have hEq : R=Q ∘ R₀ ∘ T := by
    funext z
    change Q (E.symm (z.1,b+rootLift D.spare z.2))=
      Q (E.symm ((0:X)+z.1,b+rootLift D.spare z.2))
    rw [zero_add]
  have h₃ (z : S) : ‖iteratedFDeriv ℝ 3 R z‖≤2*(L:ℝ)*‖T‖^3 := by
    rw [hEq]
    have h₀ := Q.norm_iteratedFDeriv_comp_left (x:=z) (hR₀.comp T.contDiff).contDiffAt
      (by norm_num : (3:ℕ∞ω)≤3)
    have hι := (iteratedFDeriv ℝ 3 R₀ (T z)).norm_compContinuousLinearMap_le
      (fun _ : Fin 3=>T)
    rw [←T.iteratedFDeriv_comp_right hR₀ z (by norm_num : (3:ℕ∞ω)≤3)] at hι
    have hR₁ : ‖iteratedFDeriv ℝ 3 R₀ (T z)‖≤(L:ℝ) := by
      unfold R₀
      rw [iteratedFDeriv_comp_add_left]
      exact hL _
    have hBound : ‖iteratedFDeriv ℝ 3 (R₀ ∘ T) z‖≤(L:ℝ)*‖T‖^3 := by
      refine hι.trans ?_
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right hR₁ (pow_nonneg (norm_nonneg T) 3)
    calc
      _ ≤ ‖Q‖*‖iteratedFDeriv ℝ 3 (R₀ ∘ T) z‖ := h₀
      _ ≤ 2*((L:ℝ)*‖T‖^3) := mul_le_mul hQ hBound (norm_nonneg _) (by norm_num)
      _ = _ := (mul_assoc _ _ _).symm
  have hR3 : ContDiff ℝ 3 R := by
    rw [hEq]
    exact Q.contDiff.comp (hR₀.comp T.contDiff)
  refine ⟨hR3,hSp.trans hKB,fun z=>⟨?_,?_⟩⟩
  · exact (hPay z).1.trans (mul_le_mul_of_nonneg_right hKB (by positivity))
  · intro j hj₁ hj₃
    interval_cases j
    · rw [norm_iteratedFDeriv_one]
      exact (hPay z).2.1.trans hKB
    · rw [←second_norm]
      exact (hPay z).2.2.trans hKB
    · exact (h₃ z).trans (by dsimp [B]; linarith)

theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    (E : D.Ambient≃D.Ambient) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (b : D.Erased) (hb : peek D.spare ((0:X),b)=0) :
    ∃ B : ℝ,0≤B ∧ ∀ p,
      ContDiff ℝ 3 (w D E t b p) ∧ ∀ j : ℕ,j≤3→∀ z,
        ‖iteratedFDeriv ℝ j (w D E t b p) z‖≤B*(1+‖z‖)^13 := by
  let μ := scheduledPreNoise D.C.frame D.depth D.ξ D.hist D.step
  let s := length (D.hist D.step).1 (D.hist D.step).2
  let : IsProbabilityMeasure μ := inferInstance
  obtain ⟨M,hM,hL⟩ := V0808DirectT4ClockPhaseThird.actual μ (length_pos _ _) hξ
  obtain ⟨K,hK,hR⟩ := read_third D ht E he b
  have hK₀ : 0≤K := zero_le_one.trans hK
  let B := 6*M*(1+K)^13*K^4
  refine ⟨B,by dsimp [B]; positivity,fun p=>?_⟩
  let p₀ := max 10 p
  have hp₀ : 10≤p₀ := le_max_left _ _
  have hpClip : w D E t b p=w D E t b p₀ := by unfold w f; rw [max_eq_right hp₀]
  rw [hpClip,real_spare_score D hξ hpaths E ht he b hb hp₀]
  let R := physical E D.spare (col D p₀) b
  let J := spare (d:=d) D.spare (col D p₀)
  let C := pull J
  let g := fderiv ℝ (ℓ D p₀)
  obtain ⟨hRb,hJ,hRG⟩ := hR p₀ hp₀
  obtain ⟨hG,hGB⟩ := hL p₀ hp₀
  have hC : ‖C‖≤K := (pull_norm _).trans hJ
  change ContDiff ℝ 3 (C ∘ g ∘ R) ∧ _
  refine ⟨C.contDiff.comp (hG.comp hRb),fun j hj z=>?_⟩
  have hInner (i : ℕ) (hi : i≤j) : ‖iteratedFDeriv ℝ i g (R z)‖≤M*((1+K)*(1+‖z‖))^13 := by
    have hR₀ : 1+‖R z‖≤(1+K)*(1+‖z‖) := by
      nlinarith only [(hRG z).1,norm_nonneg z]
    exact (hGB i (hi.trans hj) (R z)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR₀ 13) hM)
  have hOuter (i : ℕ) (hi₀ : 1 ≤ i) (hi : i≤j) : ‖iteratedFDeriv ℝ i R z‖≤K^i :=
    ((hRG z).2 i hi₀ (hi.trans hj)).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hK hi₀)
  have hj₀ : (j:ℕ∞ω)≤3 := by exact_mod_cast hj
  have hJet := norm_iteratedFDeriv_comp_le hG hRb hj₀ z hInner hOuter
  have hF : (j.factorial:ℝ)≤6 := by
    have hFac : j.factorial ≤ 6 := (Nat.factorial_le hj).trans_eq (by decide)
    exact_mod_cast hFac
  have hJ₀ : K^j≤K^3 := pow_le_pow_right₀ hK hj
  have hPair := C.norm_iteratedFDeriv_comp_left (x:=z) (hG.comp hRb).contDiffAt hj₀
  let Mz : ℝ := M*((1+K)*(1+‖z‖))^13
  have hMz : 0≤Mz := by dsimp only [Mz]; positivity
  have hMag : ‖iteratedFDeriv ℝ j (g ∘ R) z‖≤6*Mz*K^3 := by
    calc
      _ ≤ (j.factorial:ℝ)*Mz*K^j := hJet
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hF hMz) hJ₀ (pow_nonneg hK₀ j)
        (mul_nonneg (by norm_num) hMz)
  change ‖iteratedFDeriv ℝ j (C ∘ (g ∘ R)) z‖≤B*(1+‖z‖)^13
  calc
    _ ≤ ‖C‖*‖iteratedFDeriv ℝ j (g ∘ R) z‖ := hPair
    _ ≤ K*(6*Mz*K^3) := mul_le_mul hC hMag (norm_nonneg _) hK₀
    _ = _ := by
      dsimp only [B,Mz]
      rw [mul_pow]
      ring

end
end ColdStartV13.V0808DirectT4ClockSpareThird
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockSpareThird.actual
