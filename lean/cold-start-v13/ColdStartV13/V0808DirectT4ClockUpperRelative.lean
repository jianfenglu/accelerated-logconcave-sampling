import ColdStartV13.V0808DirectT4ClockUpperTame
import ColdStartV13.V0808MixedT4LowerRowLaw

/-! Whole upper relative score after the literal affine spatial
restore. No mixed high fourth is conditioned in this estimate. -/
namespace ColdStartV13.V0808DirectT4ClockUpperRelative
open Set MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitComplementDensity (stdDensity)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (restore rootLift)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized sideMass)
open ColdStartV13.V0808MixedT4PhysicalLower (loLog)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => X × X

private theorem gaussian_log (z : X) :
    HasFDerivAt (fun o : X=>Real.log (stdDensity o)) (-(innerSL ℝ z)) z := by
  let c : ℝ := ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ X
  have hc : 0<c := by dsimp only [c]; positivity [Real.pi_pos]
  have he : (fun o : X=>Real.log (stdDensity o))=fun o=>Real.log c+(-‖o‖^2/2) := by
    funext o
    unfold stdDensity
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp]
  have hQ : HasFDerivAt (fun o : X=>-‖o‖^2/2) (-(innerSL ℝ z)) z := by
    convert ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (-(1/2:ℝ))) using 1
    · funext y; ring
    · ext y
      simp [innerSL_apply_apply]
  rw [he]
  exact hQ.const_add _

theorem fixed_side (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hv : 10≤v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rv : D.Factor E v)
    (b : D.Erased) (hJ : Differentiable ℝ (D.heatField t b)) {A : ℝ} (hA : 0≤A)
    (hJG : ∀ x,‖fderiv ℝ (D.heatField t b) x‖≤A*(1+‖x‖)) :
    ∃ K : ℝ,0≤K ∧ ∀ z : Z,
      ‖fderiv ℝ (loLog D t rv.fullDensity b) z‖≤K*(1+‖z‖) := by
  obtain ⟨B,hB,hF⟩ := V0808DirectT4ClockUpperTame.actual D hξ hpaths ht hv E he rv
  let f := rv.fullDensity
  let B₀ := sideMass D.spare f b
  have hB₀ : 0<B₀ := rv.sideMassPos b
  let fLog := fun y : D.Ambient=>Real.log (f y)
  let J := D.heatField t b
  let R : Z→D.Ambient := fun z=>restore D.spare (b,z)
  let x₀ : D.Ambient := (0,b)
  let T : Z→L[ℝ]D.Ambient := (fst ℝ X X).prod ((rootLift D.spare).comp (snd ℝ X X))
  let P₁ := fst ℝ X X
  let P₂ := snd ℝ X X
  let C₀ : ℝ := 1+‖x₀‖+‖T‖
  have hC₀ : 0≤C₀ := by dsimp only [C₀]; positivity
  let K := B*C₀*‖T‖+A*‖P₁‖+‖P₂‖
  have hK : 0≤K := by dsimp only [K]; positivity
  have hR : R=fun z=>x₀+T z := by
    funext z
    exact Prod.ext (zero_add z.1).symm rfl
  have hRT (z : Z) : HasFDerivAt R T z := by
    rw [hR]
    exact T.hasFDerivAt.const_add x₀
  have hNF : (fun z : Z=>Real.log (normalized D.spare f b z)) =
      fun z=>fLog (R z)-Real.log B₀ := by
    funext z
    exact Real.log_div (rv.fullPos (R z)).ne' hB₀.ne'
  refine ⟨K,hK,fun z=>?_⟩
  have hF' : HasFDerivAt fLog (fderiv ℝ fLog (R z)) (R z) :=
    ((rv.fullSmooth.differentiable (by norm_num) (R z)).log (rv.fullPos (R z)).ne').hasFDerivAt
  let U := (fderiv ℝ fLog (R z)).comp T
  let V := (fderiv ℝ J z.1).comp P₁
  let W := (-(innerSL ℝ z.2)).comp P₂
  have hFU : HasFDerivAt (fun y : Z=>fLog (R y)) U z := hF'.comp z (hRT z)
  have hJV : HasFDerivAt (fun y : Z=>J y.1) V z := (hJ z.1).hasFDerivAt.comp z P₁.hasFDerivAt
  have hGW : HasFDerivAt (fun y : Z=>Real.log (stdDensity y.2)) W z :=
    (gaussian_log z.2).comp z P₂.hasFDerivAt
  have hD : HasFDerivAt (fun y : Z=>fLog (R y)-Real.log B₀+J y.1) (U+V) z :=
    (hFU.sub_const _).add hJV
  have hEq : loLog D t rv.fullDensity b =
      fun y : Z=>fLog (R y)-Real.log B₀+J y.1-Real.log (stdDensity y.2) := by
    funext y
    unfold loLog
    rw [congrFun hNF y]
  have hDR : fderiv ℝ (loLog D t rv.fullDensity b) z=U+V-W := by
    rw [hEq,fderiv_fun_sub hD.differentiableAt hGW.differentiableAt,hD.fderiv,hGW.fderiv]
  have hRbound : 1+‖R z‖≤C₀*(1+‖z‖) := by
    have h := (norm_add_le x₀ (T z)).trans (add_le_add_right (T.le_opNorm z) ‖x₀‖)
    have h' : 1+‖x₀+T z‖≤C₀*(1+‖z‖) := by
      dsimp only [C₀]
      nlinarith only [h,norm_nonneg z,norm_nonneg T,
        mul_nonneg (norm_nonneg x₀) (norm_nonneg z)]
    exact (congrArg (fun s : Z→D.Ambient=>1+‖s z‖) hR).le.trans h'
  have hU : ‖U‖≤B*C₀*‖T‖*(1+‖z‖) := by
    have h := (hF (R z)).trans (mul_le_mul_of_nonneg_left hRbound hB)
    calc
      ‖U‖ ≤ ‖fderiv ℝ fLog (R z)‖*‖T‖ := opNorm_comp_le _ _
      _ ≤ B*(C₀*(1+‖z‖))*‖T‖ := mul_le_mul_of_nonneg_right h (norm_nonneg T)
      _ = _ := by ring
  have hV : ‖V‖≤A*‖P₁‖*(1+‖z‖) := by
    calc
      ‖V‖ ≤ ‖fderiv ℝ J z.1‖*‖P₁‖ := opNorm_comp_le _ _
      _ ≤ A*(1+‖z‖)*‖P₁‖ := mul_le_mul_of_nonneg_right
        ((hJG z.1).trans (mul_le_mul_of_nonneg_left (add_le_add_right (norm_fst_le z) 1) hA))
        (norm_nonneg P₁)
      _ = _ := by ring
  have hW : ‖W‖≤‖P₂‖*(1+‖z‖) := by
    calc
      ‖W‖ ≤ ‖-(innerSL ℝ z.2)‖*‖P₂‖ := opNorm_comp_le _ _
      _ = ‖z.2‖*‖P₂‖ := by rw [norm_neg,innerSL_apply_norm]
      _ ≤ (1+‖z‖)*‖P₂‖ := mul_le_mul_of_nonneg_right
        ((norm_snd_le z).trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg P₂)
      _ = _ := mul_comm _ _
  rw [hDR]
  calc
    _ ≤ ‖U‖+‖V‖+‖W‖ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ B*C₀*‖T‖*(1+‖z‖)+A*‖P₁‖*(1+‖z‖)+‖P₂‖*(1+‖z‖) :=
      add_le_add (add_le_add hU hV) hW
    _ = _ := by dsimp only [K]; ring

end
end ColdStartV13.V0808DirectT4ClockUpperRelative
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockUpperRelative.fixed_side
