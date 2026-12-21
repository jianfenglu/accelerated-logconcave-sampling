import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainRawCosts
import ColdStartV13.V0808GainDirectNorm

/-! One exact raw Λ, bracket and gain length measure for the signed
direct remainder. Both squared prices are against this single law. -/
namespace ColdStartV13.V0808GainDirectCauchy
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.V0808GainRawKernel (Param β e)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.V0808GainRawJoint (Tape)
open ColdStartV13.V0808GainRawCosts (average)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def signed (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (F : Tape C→ℝ) (s : ℝ) : ℝ :=
  ∫ p,∫ x,let u : Param d := ((s,x),p)
    ∫ y,F (u,y) ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β u) (e C ζ u)) (β u)).fst
    ∂Λ.fst ∂bracketMeasure C.L

private theorem absInt {T : Type*} [MeasurableSpace T] (μ : Measure T) (g : T→ℝ) :
    ENNReal.ofReal |∫ x,g x ∂μ|≤∫⁻ x,ENNReal.ofReal |g x| ∂μ := by
  simpa only [Real.enorm_eq_ofReal_abs] using (enorm_integral_le_lintegral_enorm (μ:=μ) g)

theorem signed_abs (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (F : Tape C→ℝ) (hF : Measurable F) (s : ℝ) :
    ENNReal.ofReal |signed C Λ ζ F s|≤average C Λ ζ (fun y=>ENNReal.ofReal |F y|) s := by
  obtain ⟨J,hJ,hLaw⟩ := V0808GainRawKernel.actual C Λ ζ
  let : IsMarkovKernel J := hJ
  let : SFinite (bracketMeasure (C.L:ℝ)) := by unfold bracketMeasure;infer_instance
  let G : Tape C→ℝ≥0∞ := fun y=>ENNReal.ofReal |F y|
  let G₀ : Param d→ℝ≥0∞ := fun a=>∫⁻ y,G (a,y) ∂J a
  let Q : ℝ×X→ℝ≥0∞ := fun w=>let a : Param d := ((s,w.2),w.1)
    ∫⁻ y,G (a,y) ∂(sourceRetainedJoint (Λ.condKernel w.2) (axis (β a) (e C ζ a)) (β a)).fst
  have hG : Measurable G := (continuous_abs.measurable.comp hF).ennreal_ofReal
  have hG₀ : Measurable G₀ := hG.lintegral_kernel_prod_right'
  have hQ : Measurable Q := by
    have hm := hG₀.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst :
      Measurable (fun w : ℝ×X=>(((s,w.2),w.1) : Param d)))
    convert hm using 1
    funext w
    change _=(∫⁻ y,G (((s,w.2),w.1),y) ∂J ((s,w.2),w.1))
    rw [hLaw]
    rfl
  unfold signed
  refine (absInt (bracketMeasure C.L) _).trans ?_
  calc
    _≤∫⁻ p,∫⁻ x,Q (p,x) ∂Λ.fst ∂bracketMeasure C.L := by
      apply lintegral_mono; intro p
      refine (absInt Λ.fst _).trans ?_
      apply lintegral_mono; intro x
      let a : Param d := ((s,x),p)
      exact absInt (sourceRetainedJoint (Λ.condKernel x) (axis (β a) (e C ζ a)) (β a)).fst
        (fun y=>F (a,y))
    _ = _ := lintegral_lintegral_swap hQ.aemeasurable

private theorem energy {T : Type*} [MeasurableSpace T] (μ : Measure T) (f : T→X)
    (hf : Measurable f) (h : (∫⁻ a,ENNReal.ofReal (‖f a‖^2) ∂μ)≠⊤) :
    MemLp (fun a=>‖f a‖) 2 μ ∧
      (∫ a,‖f a‖^2 ∂μ)=(∫⁻ a,ENNReal.ofReal (‖f a‖^2) ∂μ).toReal := by
  have hI : Integrable (fun a=>‖f a‖^2) μ :=
    ⟨hf.norm.aestronglyMeasurable.pow 2,(hasFiniteIntegral_iff_ofReal
      (ae_of_all _ (fun _=>sq_nonneg _))).mpr (lt_top_iff_ne_top.mpr h)⟩
  have hL : MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2 hI
  have hE := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun _=>sq_nonneg _))
  exact ⟨hL.norm,(ENNReal.toReal_ofReal (integral_nonneg (fun _=>sq_nonneg _))).symm.trans
    (congrArg ENNReal.toReal hE)⟩

theorem actual (C : Data d) (νlen : Measure ℝ) [SFinite νlen]
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (B : Tape C→X→L[ℝ]X) (Z V : Tape C→X) (hB : Measurable B)
    (hZ : Measurable Z) (hV : Measurable V) (hNorm : ∀ y,‖B y‖≤Real.sqrt C.a)
    (N T : ℝ≥0∞) (hN : N≠⊤) (hT : T≠⊤)
    (hW : (∫⁻ s,average C Λ ζ (fun y=>ENNReal.ofReal (‖V y‖^2)) s ∂νlen)≤N*T)
    (hK : (∫⁻ s,average C Λ ζ (fun y=>ENNReal.ofReal (‖B y (Z y)‖^2)) s ∂νlen)≤N*T) :
    let F := fun y=>⟪B y (Z y),B y (V y)⟫_ℝ
    (∫⁻ s,ENNReal.ofReal |signed C Λ ζ F s| ∂νlen)≤
      ENNReal.ofReal (N.toReal*Real.sqrt C.a*T.toReal) := by
  intro F
  obtain ⟨μ,_,hLaw⟩ := V0808GainRawJoint.actual C νlen Λ ζ
  have hEval : Continuous (fun y : (X→L[ℝ]X) × X => y.1 y.2) :=
    continuous_fst.clm_apply continuous_snd
  have hBZ : Measurable (fun y => B y (Z y)) := hEval.measurable.comp (hB.prodMk hZ)
  have hBV : Measurable (fun y => B y (V y)) := hEval.measurable.comp (hB.prodMk hV)
  have hf : Measurable F := (show Continuous (fun y : X × X => ⟪y.1,y.2⟫_ℝ) from
    continuous_inner).measurable.comp (hBZ.prodMk hBV)
  have hVL := hLaw (fun y=>ENNReal.ofReal (‖V y‖^2)) (hV.norm.pow_const 2).ennreal_ofReal
  have hZL := hLaw (fun y=>ENNReal.ofReal (‖B y (Z y)‖^2)) (hBZ.norm.pow_const 2).ennreal_ofReal
  have hWμ : (∫⁻ y,ENNReal.ofReal (‖V y‖^2) ∂μ)≤N*T := hVL.trans_le hW
  have hKμ : (∫⁻ y,ENNReal.ofReal (‖B y (Z y)‖^2) ∂μ)≤N*T := hZL.trans_le hK
  have hNT := ENNReal.mul_ne_top hN hT
  obtain ⟨hVm,hVE⟩ := energy μ V hV (ne_top_of_le_ne_top hNT hWμ)
  obtain ⟨hKm,hKE⟩ := energy μ (fun y=>B y (Z y)) hBZ (ne_top_of_le_ne_top hNT hKμ)
  have hVW : (∫ y,‖V y‖^2 ∂μ)≤N.toReal*T.toReal := by
    rw [hVE,←ENNReal.toReal_mul]
    exact ENNReal.toReal_mono hNT hWμ
  have hZW : (∫ y,‖B y (Z y)‖^2 ∂μ)≤N.toReal*(T.toReal+0) := by
    rw [hKE,add_zero,←ENNReal.toReal_mul]
    exact ENNReal.toReal_mono hNT hKμ
  obtain ⟨hFi,hBound⟩ := V0808GainDirectNorm.direct μ B Z V C.pars.1.le
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg (le_refl (0:ℝ)) (ae_of_all _ hNorm)
    hf.aestronglyMeasurable hVm hKm hVW hZW
  exact (lintegral_mono fun s=>signed_abs C Λ ζ F hf s).trans
    ((hLaw (fun y=>ENNReal.ofReal |F y|) ((continuous_abs.measurable.comp hf).ennreal_ofReal)).ge.trans
      ((ofReal_integral_eq_lintegral_ofReal hFi.abs (ae_of_all _ (fun _=>abs_nonneg _))).ge.trans
        (ENNReal.ofReal_le_ofReal (by simpa only [add_zero] using hBound))))

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainDirectCauchy.actual
end
end ColdStartV13.V0808GainDirectCauchy
