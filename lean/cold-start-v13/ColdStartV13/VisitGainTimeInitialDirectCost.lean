import ColdStartV13.VisitGainTimeInitialWindowCurvature
import ColdStartV13.VisitNativeDirectErrorPrice

/-! On the single original clock/tape measure the exact direct-time
remainder costs sqrt(a) times the paid velocity and B_* budgets.
The B_* receiver keeps the original sampled length in its integral. -/
namespace ColdStartV13.VisitGainTimeInitialDirectCost
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitGainTimeInitialWindowMeasure (Tape)
open ColdStartV13.VisitGainTimeInitialL2Window (Shared)
open ColdStartV13.VisitGainTimeInitialDirectBorel
open ColdStartV13.VisitGainTimeInitialWindowFields
open ColdStartV13.VisitGainTimeInitialWindowCurvature
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {d : ℕ}
local notation "X" => Space d

private theorem energy {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (f : A→X) (h : Measurable f) (hf : (∫⁻ y,ENNReal.ofReal (‖f y‖^2) ∂μ)≠⊤) :
    MemLp (fun y=>‖f y‖) 2 μ ∧
      (∫ y,‖f y‖^2 ∂μ)=(∫⁻ y,ENNReal.ofReal (‖f y‖^2) ∂μ).toReal := by
  have hI : Integrable (fun y=>‖f y‖^2) μ :=
    ⟨h.norm.aestronglyMeasurable.pow 2,(hasFiniteIntegral_iff_ofReal
      (ae_of_all _ (fun y=>sq_nonneg ‖f y‖))).mpr (lt_top_iff_ne_top.mpr hf)⟩
  have hL : MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).2 hI
  have hE := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun y=>sq_nonneg ‖f y‖))
  refine ⟨hL.norm,?_⟩
  exact (ENNReal.toReal_ofReal (integral_nonneg (fun y=>sq_nonneg ‖f y‖))).symm.trans
    (congrArg ENNReal.toReal hE)

theorem actual (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (M : Measure (Tape C)) (hM : Shared C step Λ ζ M)
    (P T : ℝ) (hP : 0≤P) (hT : 0≤T)
    (hPaid : (∫⁻ y,pertSq C (render C Λ ζ y) ∂M)≤ENNReal.ofReal (P*T)) :
    let B := ∫⁻ y,lengthSq C (render C Λ ζ y) ∂M
    let E := fun y : Tape C=>
      let q := render C Λ ζ y
      inner ℝ (score C q) (HessRoot C q (perturbation C (clipped q)))
    B≠⊤ → Integrable E M ∧ (∫ y,|E y| ∂M)≤max P 32*Real.sqrt C.a*(T+B.toReal) := by
  intro B E hB
  let F := render C Λ ζ
  let V := perturbation C ∘ clipped ∘ F
  let Z := fun y=> (F y).2.2.2
  let R := HessRoot C ∘ F
  let P₀ := max P 32
  have hFM := render_meas C Λ ζ
  have hVM : Measurable V := (perturbation_meas C).comp hFM
  have hZM : Measurable Z := measurable_snd.snd.snd.comp hFM
  have hRM : Measurable R := (HessRoot_cont C).measurable.comp hFM
  have hEval : Continuous (fun q : (X →L[ℝ] X)×X => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hRV : Measurable (fun y => R y (V y)) := hEval.measurable.comp (hRM.prodMk hVM)
  have hG : Measurable E := continuous_inner.measurable.comp (((score_meas C).comp hFM).prodMk hRV)
  have hVfin : (∫⁻ y,ENNReal.ofReal (‖V y‖^2) ∂M)≠⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hPaid
  let K := fun y=>R y (Z y)
  have hKM : Measurable K := hEval.measurable.comp (hRM.prodMk hZM)
  have hCurv : (∫⁻ y,ENNReal.ofReal (‖K y‖^2) ∂M)≤32*B :=
    VisitGainTimeInitialWindowCurvature.actual C step Λ ζ M hM
  have hbFin : 32*B≠⊤ := ENNReal.mul_ne_top (by simp) hB
  have hKfin : (∫⁻ y,ENNReal.ofReal (‖K y‖^2) ∂M)≠⊤ :=
    ne_top_of_le_ne_top hbFin hCurv
  obtain ⟨hV,hVeq⟩ := energy M V hVM hVfin
  obtain ⟨hK,hKeq⟩ := energy M K hKM hKfin
  have hv : (∫ y,‖V y‖^2 ∂M)≤P₀*T := by
    rw [hVeq]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hPaid
    rw [ENNReal.toReal_ofReal (mul_nonneg hP hT)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hT)
  have hk : (∫ y,‖K y‖^2 ∂M)≤P₀*(T+B.toReal) := by
    rw [hKeq]
    have h := ENNReal.toReal_mono hbFin hCurv
    rw [ENNReal.toReal_mul] at h
    norm_num only [ENNReal.toReal_ofNat] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg).trans
      (mul_le_mul_of_nonneg_left (by linarith) (show 0≤P₀ from zero_le_one.trans
        ((by norm_num : (1:ℝ)≤32).trans (le_max_right _ _)))))
  have hR : ∀ᵐ y ∂M,‖R y‖≤Real.sqrt C.a :=
    ae_of_all _ fun y=>(VisitGainTimeInitialDirectGeometry.geometry C (F y)).2.2
  exact VisitNativeDirectErrorPrice.direct M R Z V C.pars.1.le (hP.trans (le_max_left _ _)) hT
    ENNReal.toReal_nonneg hR hG.aestronglyMeasurable hV hK hv hk

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialDirectCost
