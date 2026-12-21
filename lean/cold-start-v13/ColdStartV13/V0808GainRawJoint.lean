import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainRawKernel
import ColdStartV13.VisitCoefficientNativeResidualBorel

/-! The same raw Markov kernel carries the gain W, K, and direct
pairing. Only the external length changes between Ω and Av. No
joint version of a separately fitted inverse or likelihood is used. -/
namespace ColdStartV13.V0808GainRawJoint
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.V0808GainRawKernel (Param x β e parameters)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

abbrev Tape (C : Data d) := Param d×ArraySpace (Total C.p C.H+1) d

def score (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (w : Tape C) : X :=
  z (Λ.condKernel (x w.1)) (β w.1) (normalizedRead (β w.1) (e C ζ w.1) w.2)

theorem measurable_score (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) : Measurable (score C Λ ζ) := by
  obtain ⟨hx,_,_,hb,_,hb₁,he,_⟩ := parameters C ζ
  let K := Λ.condKernel.comap (x (d:=d)) hx
  have h := VisitCoefficientNativeResidualBorel.read_vector_meas K β hb hb₁ (e C ζ) he
  change Measurable (fun w : Tape C=>z (Λ.condKernel (x w.1)) (β w.1) (normalizedRead (β w.1) (e C ζ w.1) w.2))
  simpa only [K,Kernel.comap_apply] using h

theorem actual (C : Data d) (νlen : Measure ℝ) [SFinite νlen]
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) :
    ∃ M : Measure (Tape C), SFinite M ∧
      ∀ F : Tape C→ℝ≥0∞, Measurable F →
        (∫⁻ y,F y ∂M)=
          ∫⁻ s,∫⁻ x,∫⁻ p,let u : Param d := ((s,x),p)
            ∫⁻ y,F (u,y) ∂(sourceRetainedJoint (Λ.condKernel x)
              (axis (β u) (e C ζ u)) (β u)).fst ∂bracketMeasure C.L ∂Λ.fst ∂νlen := by
  let P := bracketMeasure (C.L:ℝ)
  let : SFinite P := by unfold P bracketMeasure; infer_instance
  obtain ⟨J,hJ,hJlaw⟩ := V0808GainRawKernel.actual C Λ ζ
  let : IsMarkovKernel J := hJ
  let M := ((νlen.prod Λ.fst).prod P) ⊗ₘ J
  refine ⟨M,inferInstance,?_⟩
  intro F hF
  let K : Param d→ℝ≥0∞ := fun u=>∫⁻ y,F (u,y) ∂J u
  have hK : Measurable K := hF.lintegral_kernel_prod_right'
  change (∫⁻ y,F y ∂(((νlen.prod Λ.fst).prod P) ⊗ₘ J))=_
  rw [Measure.lintegral_compProd hF]
  change (∫⁻ q,K q ∂(νlen.prod Λ.fst).prod P)=_
  rw [lintegral_prod _ hK.aemeasurable,lintegral_prod _ hK.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr; intro s
  apply lintegral_congr; intro x
  apply lintegral_congr; intro p
  change (∫⁻ y,F (((s,x),p),y) ∂J ((s,x),p))=_
  exact congrArg (fun μ : Measure (ArraySpace (Total C.p C.H+1) d)=>
    ∫⁻ y,F (((s,x),p),y) ∂μ) (hJlaw ((s,x),p))

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainRawJoint.actual
#print axioms measurable_score
#assert_standard_axioms ColdStartV13.V0808GainRawJoint.measurable_score
end
end ColdStartV13.V0808GainRawJoint
