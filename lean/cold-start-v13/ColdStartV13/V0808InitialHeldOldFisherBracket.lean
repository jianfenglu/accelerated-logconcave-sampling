import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHeldOldFisherAv

/-! Nonnegative old-position Fisher on the original precision bracket.
The Tonelli exchange is applied to the actual conditional Gaussian
observation rather than to an unspecified scalar envelope. -/
namespace ColdStartV13.V0808InitialHeldOldFisherBracket
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.V0808InitialHeldOldFisherAv (observedFibre observed_phase)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => (X×X)

theorem measurable_observed (Λ : Measure S) [IsProbabilityMeasure Λ]
    (F : ℝ→S→ℝ≥0∞) (mF : Measurable (Function.uncurry F)) :
    Measurable (fun a : X×ℝ=>observedFibre Λ (max 10 a.2) a.1 (F a.2)) := by
  let A := X×ℝ
  let K : Kernel A S :=
    (Λ.condKernel.prod (Kernel.const X (stdGaussian X))).comap Prod.fst measurable_fst
  let b := fun p : ℝ=>precisionGain (max 10 p)
  have mB : Measurable b := by unfold b precisionGain; fun_prop
  have mS : Measurable (fun p=>Real.sqrt (1-(b p)^2)) :=
    (measurable_const.sub (mB.pow_const 2)).sqrt
  let U := fun a : A×S=>(a.1.2,(a.1.1,b a.1.2 • a.2.1+
    Real.sqrt (1-(b a.1.2)^2) • a.2.2))
  have mU : Measurable U := measurable_fst.snd.prodMk (measurable_fst.fst.prodMk
    (((mB.comp measurable_fst.snd).smul measurable_snd.fst).add
      ((mS.comp measurable_fst.snd).smul measurable_snd.snd)))
  have h := (mF.comp mU).lintegral_kernel_prod_right' (κ:=K)
  simpa only [U,K,b,observedFibre,Kernel.comap_apply,Kernel.prod_apply,Kernel.const_apply,
    Function.comp_apply,Function.uncurry] using h

theorem actual (Λ : Measure S) [IsProbabilityMeasure Λ] (L : ℝ)
    [IsProbabilityMeasure (bracketMeasure L)] (F : ℝ→S→ℝ≥0∞)
    (mF : Measurable (Function.uncurry F)) (I : ℝ≥0∞)
    (hF : ∀ p : ℝ,
      (∫⁻ a,F p a ∂momentumObservedLaw Λ (precisionGain (max 10 p))
        (Real.sqrt (1-(precisionGain (max 10 p))^2)))≤I) :
    (∫⁻ x,∫⁻ p,observedFibre Λ (max 10 p) x (F p) ∂bracketMeasure L ∂Λ.fst)≤I := by
  have mH := measurable_observed Λ F mF
  have hSwap := lintegral_lintegral_swap (μ:=Λ.fst) (ν:=bracketMeasure L)
    (f:=fun x p=>observedFibre Λ (max 10 p) x (F p)) mH.aemeasurable
  rw [hSwap]
  calc
    _ ≤ ∫⁻ _ : ℝ,I ∂bracketMeasure L := by
      apply lintegral_mono
      intro p
      have mFp : Measurable (F p) := mF.comp (measurable_const.prodMk measurable_id)
      exact (observed_phase Λ (max 10 p) (F p) mFp).trans_le (hF p)
    _ = I := by simp

end
end ColdStartV13.V0808InitialHeldOldFisherBracket
#assert_standard_axioms ColdStartV13.V0808InitialHeldOldFisherBracket.measurable_observed
#print axioms ColdStartV13.V0808InitialHeldOldFisherBracket.measurable_observed
#assert_standard_axioms ColdStartV13.V0808InitialHeldOldFisherBracket.actual
#print axioms ColdStartV13.V0808InitialHeldOldFisherBracket.actual
