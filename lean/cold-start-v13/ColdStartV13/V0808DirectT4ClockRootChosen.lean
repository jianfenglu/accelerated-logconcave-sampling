import ColdStartV13.V0808DirectT4ClockLowerRead
import ColdStartV13.V0808MixedT4RawNativeMultiplier

/-! Smoothness and growth of the already checked *literal* padded root
multiplier. It is a constant linear projection of the derivative of the
same inverse chart; no fifth derivative or additional matrix is used. -/
namespace ColdStartV13.V0808DirectT4ClockRootChosen
open Set ContinuousLinearMap
open scoped NNReal ContDiff
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen readRoot injectRoot)
noncomputable section
variable {d : ℕ}

theorem actual (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) :
    ContDiff ℝ 2 (chosen D E) ∧ ∃ K : ℝ,0≤K ∧
      ∀ r,‖fderiv ℝ (chosen D E) r‖≤K := by
  let X := Space d
  let A := D.Ambient
  let P := (compL ℝ X A X).flip (injectRoot D)
  let Q := compL ℝ A A X (readRoot D)
  let M := sampleLength (1/16) D.g₁ D.g₂ • (P.comp Q)
  obtain ⟨_,hI,L,K,hP⟩ := V0808DirectT4ClockLowerRead.chart D.C ht D.root E he
  have hEq : chosen D E=M ∘ fderiv ℝ (⇑E.symm) := rfl
  have hC : ContDiff ℝ 2 (M ∘ fderiv ℝ (⇑E.symm)) :=
    M.contDiff.comp (hI.fderiv_right (m:=2) (by norm_num))
  have hLip : LipschitzWith (‖M‖₊*K) (M ∘ fderiv ℝ (⇑E.symm)) :=
    M.lipschitzWith.comp hP.dlip
  rw [hEq]
  exact ⟨hC,((‖M‖₊*K : NNReal):ℝ),(‖M‖₊*K).coe_nonneg,
    fun r=>(hC.differentiable (by norm_num) r).hasFDerivAt.le_of_lipschitz hLip⟩

theorem fixed_side (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (b : D.Erased) :
    ContDiff ℝ 2 (fun x=>chosen D E (x,b)) ∧ ∃ K : ℝ,0≤K ∧
      ∀ x,‖fderiv ℝ (fun y=>chosen D E (y,b)) x‖≤K := by
  let X := Space d
  let T := ContinuousLinearMap.inl ℝ X D.Erased
  obtain ⟨hN,K,hK,hND⟩ := actual D ht E he
  have hA : ContDiff ℝ 2 (fun x : X=>(x,b)) := contDiff_id.prodMk contDiff_const
  refine ⟨hN.comp hA,K*‖T‖,mul_nonneg hK (norm_nonneg T),fun x=>?_⟩
  have hT : HasFDerivAt (fun y : X=>(y,b)) T x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const b x)
  have hD := ((hN.differentiable (by norm_num) (x,b)).hasFDerivAt.comp x hT).fderiv
  exact (congrArg norm hD).le.trans ((opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hND (x,b)) (norm_nonneg T)))

end
end ColdStartV13.V0808DirectT4ClockRootChosen
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockRootChosen.actual
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockRootChosen.fixed_side
