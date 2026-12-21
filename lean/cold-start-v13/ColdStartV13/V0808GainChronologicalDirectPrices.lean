import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainAllChartBook
import ColdStartV13.V0808GainDirectAbsorb
import ColdStartV13.V0808GainUniformPhysicalTangent
import ColdStartV13.VisitCoefficientHSContraction

/-! Both chronological direct Hessian error prices, with a common physical
chart fixed before choosing gain, length, precision, or the input law.
The fresh and mixed-adjoint terms of the derivative are not asserted here. -/
namespace ColdStartV13.V0808GainChronologicalDirectPrices
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total bare)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (bodyEmb)
open ColdStartV13.VisitCoefficientPhysicalPath (bare_mass)
open ColdStartV13.V0808GainUniformPhysicalTangent (uniform test wideTest)
open ColdStartV13.V0808GainAllChartBook (height Material)
open ColdStartV13.VisitActualPathHessianPrice (pathRadius)
open ColdStartV13.V0808PaidGainHessian (root)
open ColdStartV13.V0808GainRawJoint (Tape score)
open ColdStartV13.V0808GainRawCosts (state perturb)
open ColdStartV13.V0808GainSquareBills (τ P A)
open ColdStartV13.V0808GainAvTail (bill)
open ColdStartV13.V0808GainDirectCauchy (signed)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open scoped ENNReal RealInnerProductSpace BigOperators ContDiff
noncomputable section
variable {d p h : ℕ}
local notation "X" => Space d

/-- Physical length velocity on the actual chart; the spare is not a
triangular-displacement column. Every body coefficient is the derivative
of the original retained map s ↦ s * bare. -/
def lengthTest (ζ : Reduction p (h+1)) : Fin (M p h)→ℝ :=
  Fin.snoc (bare p (h+1) ζ ∘ (bodyEmb (p:=p) (h:=h))) 0

theorem lengthTest_body (ζ : Reduction p (h+1))
    (i : Fin (VisitActualTraceSlots.physicalCount p h+VisitStackAuxiliaryFullLabels.size p h))
    (s : ℝ) :
    HasDerivAt (fun u=>VisitCoefficientPhysicalPath.retained p (h+1) ζ u (bodyEmb i))
      (lengthTest ζ i.castSucc) s := by
  simpa only [VisitCoefficientPhysicalPath.retained,lengthTest,Fin.snoc_castSucc,
    Function.comp_apply,one_mul] using ((hasDerivAt_id' s).mul_const (bare p (h+1) ζ (bodyEmb i)))

private theorem length_mass (hp : 1≤p) (ζ : Reduction p (h+1)) :
    (∑ j,(lengthTest ζ j)^2)≤4 := by
  unfold lengthTest
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,zero_pow (by decide : (2:ℕ)≠0),add_zero,
    Function.comp_apply]
  let I := bodyEmb (p:=p) (h:=h)
  change (∑ k,(bare p (h+1) ζ (I k))^2)≤4
  have hSub : (∑ k ∈ Finset.univ.map I,(bare p (h+1) ζ k)^2)≤
      ∑ k,(bare p (h+1) ζ k)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _=>sq_nonneg _)
  rw [Finset.sum_map] at hSub
  exact (hSub.trans (bare_mass hp ζ)).trans (by norm_num)

private theorem wide_scale {H : ℕ} (ζ : Reduction p H) (s : ℝ) (j : Fin (Total p H)) :
    wideTest ζ s j=s*wideTest ζ 1 j := by
  refine Fin.cases ?_ (fun k=>?_) j
  · simp [wideTest]
  · refine Fin.addCases (fun i=>?_) (fun i=>?_) k
    · simp only [wideTest,Fin.cases_succ,Fin.addCases_left,one_mul]
    · simp only [wideTest,Fin.cases_succ,Fin.addCases_right,mul_zero]

private theorem test_scale (ζ : Reduction p (h+1)) (s : ℝ) (i : Fin (M p h)) :
    test ζ s i=s*test ζ 1 i := by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [test]
  · simpa only [test,Fin.snoc_castSucc,Function.comp_apply] using
      wide_scale ζ s ((bodyEmb (p:=p) (h:=h)) j)

/-- The nested signed original law with the exact old exponents, taking
absolute value only after the precision and observation expectations. -/
def Paid (C : Data d) (t : ℝ) (u : C.ClockChoice) (j : C.Idx)
    (E : State d (M C.p (C.H-1))≃State d (M C.p (C.H-1)))
    (c : Fin (M C.p (C.H-1))→ℝ) (hr : 0<pathRadius (C.w t u j).d)
    (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H)
    (w : ℝ→ℝ→Fin (M C.p (C.H-1))→ℝ) : Prop :=
  let D := (lift (d:=d) c).adjoint
  let B := fun y : Tape C=>let a := E (state C (height C) y)
    root C _ hr (a.1+D a.2)
  let V := fun y=>D (perturb C (height C) Λ ζ E w y)
  let F := fun y=>⟪B y ((τ C t j) • score C Λ ζ y),B y (V y)⟫_ℝ
  let T := (bill C step Λ ν Ipos).toReal
  (∫⁻ s,ENNReal.ofReal |signed C Λ ζ F s| ∂survivalMeasure d step)≤
      ENNReal.ofReal ((P C).toReal*Real.sqrt C.a*T) ∧
  (∫⁻ s,ENNReal.ofReal |signed C Λ ζ F s| ∂law d step)≤
      ENNReal.ofReal ((A C).toReal*Real.sqrt C.a*T)

/-- One literal chart for both coordinates. No geometry, law price,
or error-payment hypothesis: these are supplied by the physical selector. -/
theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (u : C.ClockChoice) (j : C.Idx) :
    let S := State d (M C.p (C.H-1))
    ∃ (E : S≃S) (c : Fin (M C.p (C.H-1))→ℝ)
      (hr : 0<pathRadius (C.w t u j).d),
      Material C t u j E c ∧ ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧
      ∀ (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
        (ν : Measure X) [IsProbabilityMeasure ν],
        klDiv Λ (ν.prod (stdGaussian X))≠⊤ → ∀ (Ipos : ℝ≥0∞),Ipos≠⊤ →
        ∀ (ζ : Reduction C.p C.H) (θ : Icc (0:ℝ) 1),
          Paid C t u j E c hr step Λ ν Ipos ζ
            (fun _ _=>lengthTest (height C ▸ ζ : Reduction C.p ((C.H-1)+1))) ∧
          Paid C t u j E c hr step Λ ν Ipos (uniform ζ θ)
            (fun s _=>test (height C ▸ ζ : Reduction C.p ((C.H-1)+1)) s) := by
  intro S
  obtain ⟨E,c,hMat,hE,hEi,_,_,_,_,hRad,hr,hOne,hK,hW⟩ :=
    V0808GainAllChartBook.actual C ht u j
  refine ⟨E,c,hr,hMat,hE,hEi,?_⟩
  intro step Λ _ ν _ hKL Ipos hI ζ θ
  let ζ₀ := (height C ▸ ζ : Reduction C.p ((C.H-1)+1))
  let D := (lift (d:=d) c).adjoint
  have hD : ‖D‖≤1 := by
    change ‖(lift (d:=d) c).adjoint‖≤1
    rw [LinearIsometryEquiv.norm_map]
    have hOp := VisitCoefficientHSContraction.lift_op (d:=d) c
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    nlinarith only [hOp,hRad,sq_nonneg (pathRadius (C.w t u j).d)]
  have pay (z : Reduction C.p C.H) (w : ℝ→ℝ→Fin (M C.p (C.H-1))→ℝ)
      (hm : ∀i,Measurable (fun y : ℝ×ℝ=>w y.1 y.2 i))
      (hb : ∀ s∈Icc (0:ℝ) (1/16),∀ q : ℝ,10≤q→∑i,(w s q i)^2≤4) :
      Paid C t u j E c hr step Λ ν Ipos z w :=
    V0808GainDirectAbsorb.actual C (height C) step ht u j z Λ ν hKL Ipos hI
      E hE D hD hr hOne rfl hK w hm hb hW
  constructor
  · exact pay ζ _ (fun _=>measurable_const) (fun _ _ _ _=>length_mass C.p1 ζ₀)
  · apply pay (uniform ζ θ)
    · intro i
      change Measurable (fun y : ℝ×ℝ=>test ζ₀ y.1 i)
      rw [show (fun y : ℝ×ℝ=>test ζ₀ y.1 i)=(fun y=>y.1*test ζ₀ 1 i) from
        funext (fun y=>test_scale ζ₀ y.1 i)]
      exact measurable_fst.mul measurable_const
    · intro s hs _ _
      exact (V0808GainUniformPhysicalTangent.test_mass C.p1 ζ₀ s).trans
        ((pow_le_pow_left₀ hs.1 hs.2 2).trans (by norm_num))

end
end ColdStartV13.V0808GainChronologicalDirectPrices
#assert_standard_axioms ColdStartV13.V0808GainChronologicalDirectPrices.lengthTest_body
#assert_standard_axioms ColdStartV13.V0808GainChronologicalDirectPrices.actual
