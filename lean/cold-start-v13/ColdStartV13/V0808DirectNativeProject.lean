import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectNativeWindow

/-! Contract the actual native half-clock tape only over its history
position and retained raw array, leaving the true precision outside
the absolute value. This is the absolute joint bill needed by the
signed time/precision FTC, not the weaker average of the signed rate. -/
namespace ColdStartV13.V0808DirectNativeProject
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.V0808DirectNativeWindow (Tape Shared)
open ColdStartV13.V0808DirectNativeKernel (Param β e)
open ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.OuterTableColumns (bracketMeasure)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)
local notation "A" => (ℝ×ℝ)×ℝ

def window (C : Data d) (step : ℕ) : Measure A :=
  ((volume.restrict I).prod (law d step)).prod (bracketMeasure C.L)

def native (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (F : Tape C→ℝ) (z : A) : ℝ :=
  ∫ x,let q : Param d := ((z.1.2,x),z.2)
    ∫ y,F ((z.1.1,q),y) ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β q) (e C ζ q)) (β q)).fst
    ∂Λ.fst

private theorem absIntegral {S : Type*} [MeasurableSpace S] (μ : Measure S) (g : S→ℝ) :
    ENNReal.ofReal |∫ y,g y ∂μ|≤∫⁻y,ENNReal.ofReal |g y| ∂μ := by
  simpa only [Real.enorm_eq_ofReal_abs] using (enorm_integral_le_lintegral_enorm (μ:=μ) g)

theorem actual (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (M : Measure (Tape C)) (hM : Shared C step Λ ζ M)
    (F : Tape C→ℝ) (hF : Measurable F) (hI : Integrable F M) :
    Measurable (native C Λ ζ F) ∧ Integrable (native C Λ ζ F) (window C step) ∧
      (∫ z,|native C Λ ζ F z| ∂window C step)≤∫ y,|F y| ∂M := by
  let P := ℝ×Param d
  let Y := ArraySpace (Total C.p C.H+1) d
  let π := bracketMeasure (C.L:ℝ)
  let : SFinite π := by unfold π bracketMeasure;infer_instance
  let : SFinite (law d step) := by unfold law;infer_instance
  obtain ⟨J,hJ,hJLaw⟩ := V0808DirectNativeKernel.actual C Λ ζ
  let : IsMarkovKernel J := hJ
  let K : Kernel P Y := J.comap Prod.snd measurable_snd
  have hK (q : P) : K q=(sourceRetainedJoint (Λ.condKernel q.2.1.2)
      (axis (β q.2) (e C ζ q.2)) (β q.2)).fst := by
    rw [show K q=J q.2 from Kernel.comap_apply _ _ _]
    exact hJLaw q.2
  let U : P→ℝ := fun q=>∫ y,F (q,y) ∂K q
  let B : P→ℝ≥0∞ := fun q=>∫⁻ y,ENNReal.ofReal |F (q,y)| ∂K q
  have hU : StronglyMeasurable U := hF.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)
  have hAbs : Measurable (fun y=>ENNReal.ofReal |F y|) :=
    (continuous_abs.measurable.comp hF).ennreal_ofReal
  have hB : Measurable B := hAbs.lintegral_kernel_prod_right'
  let Q : A×X→P := fun z=>(z.1.1.1,((z.1.1.2,z.2),z.1.2))
  have hQ : Measurable Q := measurable_fst.fst.fst.prodMk
    ((measurable_fst.fst.snd.prodMk measurable_snd).prodMk measurable_fst.snd)
  have hEq : native C Λ ζ F=(fun z=>∫ x,U (Q (z,x)) ∂Λ.fst) := by
    funext z
    apply integral_congr_ae
    refine ae_of_all _ (fun x=>?_ )
    change (∫ y,F (Q (z,x),y) ∂
      (sourceRetainedJoint (Λ.condKernel x) (axis (β (Q (z,x)).2) (e C ζ (Q (z,x)).2)) (β (Q (z,x)).2)).fst)
        =∫ y,F (Q (z,x),y) ∂K (Q (z,x))
    rw [hK (Q (z,x))]
  have hR : Measurable (native C Λ ζ F) := by
    rw [hEq]
    exact (hU.comp_measurable hQ).integral_prod_right'.measurable
  have hPoint (z : A) :
      ENNReal.ofReal |native C Λ ζ F z|≤∫⁻ x,B (Q (z,x)) ∂Λ.fst := by
    rw [hEq]
    exact (absIntegral Λ.fst (fun x=>U (Q (z,x)))).trans
      (lintegral_mono (fun x=>absIntegral (K (Q (z,x))) (fun y=>F (Q (z,x),y))))
  have hBM : (∫⁻ z,ENNReal.ofReal |native C Λ ζ F z| ∂window C step)≤
      ENNReal.ofReal (∫ y,|F y| ∂M) := by
    rw [ofReal_integral_eq_lintegral_ofReal hI.abs (ae_of_all _ (fun y=>abs_nonneg (F y))),hM _ hAbs]
    unfold window
    have hG : Measurable (fun z : A=>ENNReal.ofReal |native C Λ ζ F z|) :=
      (continuous_abs.measurable.comp hR).ennreal_ofReal
    rw [lintegral_prod _ hG.aemeasurable]
    rw [lintegral_prod _ (hG.lintegral_prod_right').aemeasurable]
    apply lintegral_mono
    intro t
    apply lintegral_mono
    intro r
    refine (lintegral_mono (fun p=>hPoint ((t,r),p))).trans_eq ?_
    have hZ : Measurable (fun z : ℝ×X=>B (t,((r,z.2),z.1))) :=
      hB.comp (measurable_const.prodMk ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
    change (∫⁻ p,∫⁻ x,B (t,((r,x),p)) ∂Λ.fst ∂π)=_
    rw [lintegral_lintegral_swap hZ.aemeasurable]
    apply lintegral_congr;intro x
    apply lintegral_congr;intro p
    unfold B
    rw [hK (t,((r,x),p))]
  have hAbsI : Integrable (fun z=>|native C Λ ζ F z|) (window C step) :=
    ⟨(continuous_abs.measurable.comp hR).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _=>abs_nonneg _))).2
        (hBM.trans_lt ENNReal.ofReal_lt_top)⟩
  have hRI : Integrable (native C Λ ζ F) (window C step) :=
    (integrable_norm_iff hR.aestronglyMeasurable).1 (by simpa only [Real.norm_eq_abs] using hAbsI)
  have hc : 0≤∫ y,|F y| ∂M := integral_nonneg (fun _=>abs_nonneg _)
  rw [←ofReal_integral_eq_lintegral_ofReal hAbsI (ae_of_all _ (fun _=>abs_nonneg _))] at hBM
  exact ⟨hR,hRI,(ENNReal.ofReal_le_ofReal_iff hc).1 hBM⟩

end
end ColdStartV13.V0808DirectNativeProject

#assert_standard_axioms ColdStartV13.V0808DirectNativeProject.actual
#print axioms ColdStartV13.V0808DirectNativeProject.actual
