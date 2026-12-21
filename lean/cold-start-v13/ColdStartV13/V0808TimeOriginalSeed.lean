import ColdStartV13.VisitSharpSeed
import ColdStartV13.V0106SeedMarks
import ColdStartV13.VisitEdropInitialCompactPhase
import ColdStartV13.VisitEdropInitialConditionalMarks

/-! At j=0 the actual old law is the Gaussian seed, not a positive
history and not the positive-history zero-length approximation. The
genuine old momentum score and curvature vanish for any observed spare
read, hence also for the root-only row at any sampled length. -/
namespace ColdStartV13.V0808TimeOriginalSeed
open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.RandomLengthDisintegration (pastKernel)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitEdropInitialConditionalMarks (floor sourceZ sourceZ_eq sourceQ_eq)
noncomputable section
variable {d grid h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total grid (h+1)+1) d
local notation "Ω" => (X×X)×(X×Y)
local notation "γ" => stdGaussian X

theorem actual (F : Frame grid q L X) (depth : ℕ) (ξ : ℝ) (hist : Fin 0→ℝ)
    (oRead : Ω→X) (U : ℝ→Ω→X) (H : ℝ→Ω→(X→L[ℝ]X)) (s p : ℝ) :
    let Λ := pastKernel F depth ξ 0 hist
    letI : IsProbabilityMeasure Λ := by
      change IsProbabilityMeasure (pastKernel F depth ξ 0 hist)
      rw [VisitSharpSeed.zero_phase]
      infer_instance
    let P := VisitEdropInitialCompactPhase.source (p:=grid) (h:=h) Λ
    let Z := fun o : Ω=>sourceZ Λ (floor p) (o.1.2,oRead o)
    let C₀ := fun t=>∫ o,inner ℝ (U t o) (Z o) ∂P
    let K := fun t=>∫ o,inner ℝ (Z o) (H t o (Z o)) ∂P
    (∀ᵐ o ∂P,Z o=0 ∧ VisitInitialSignedNeumann.sourceQ Λ (floor p) (o.1.2,oRead o)=0) ∧
    (∀t,C₀ t=0 ∧ K t=0 ∧ HasDerivAt C₀ (s*K t) t) := by
  intro Λ P Z C₀ K
  have hΛ : Λ=(γ).prod γ := VisitSharpSeed.zero_phase F depth ξ hist
  have hP : P=((γ).prod γ).prod ((γ).prod (stdGaussian Y)) := by
    unfold P VisitEdropInitialCompactPhase.source
    rw [hΛ,Measure.prod_swap]
  let b := precisionGain (floor p)
  have hB : b^2<1 := by
    have hPos : 0≤floor p := (by norm_num : (0:ℝ)≤10).trans (le_max_left _ _)
    have hD : 0<1+floor p := by linarith
    unfold b precisionGain
    rw [Real.sq_sqrt (div_nonneg hPos hD.le)]
    exact (div_lt_one₀ hD).2 (by linarith)
  have seed_marks (μ : Measure (X×X)) [IsProbabilityMeasure μ]
      (hμ : μ=(γ).prod γ) :
      ∀ᵐ o : Ω ∂(((γ).prod γ).prod ((γ).prod (stdGaussian Y))),
        sourceZ μ (floor p) (o.1.2,oRead o)=0 ∧
          VisitInitialSignedNeumann.sourceQ μ (floor p) (o.1.2,oRead o)=0 := by
    subst μ
    let ν : Measure (X×Y) := (γ).prod (stdGaussian Y)
    let : IsProbabilityMeasure (stdGaussian Y) := isProbabilityMeasure_stdGaussian
    let : IsProbabilityMeasure ν := Measure.prod.instIsProbabilityMeasure (γ) (stdGaussian Y)
    let : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
    let : SFinite ν := inferInstance
    let Pmark : X→Prop := fun x=>∀ β : ℝ, β^2<1 →
      VisitCoefficientReadJets.z (((γ).prod γ).condKernel x) β=0 ∧
        VisitCoefficientReadJets.Q (((γ).prod γ).condKernel x) β=0
    have h₀ : ∀ᵐ x ∂γ, Pmark x := V0106SeedMarks.entrance (d:=d) γ
    have h₁ : ∀ᵐ x : X×X ∂(γ).prod γ,Pmark x.2 :=
      (Measure.quasiMeasurePreserving_snd (μ:=γ) (ν:=γ)).ae h₀
    have h₂ : ∀ᵐ o : Ω ∂((γ).prod γ).prod ν,Pmark o.1.2 :=
      (Measure.quasiMeasurePreserving_fst (μ:=(γ).prod γ) (ν:=ν)).ae h₁
    filter_upwards [h₂] with o ho
    obtain ⟨hz,hq⟩ := ho b hB
    change VisitCoefficientReadJets.z (((γ).prod γ).condKernel o.1.2) b=0 at hz
    change VisitCoefficientReadJets.Q (((γ).prod γ).condKernel o.1.2) b=0 at hq
    simp only [sourceZ_eq,sourceQ_eq]
    exact ⟨congrFun hz (oRead o),congrFun hq (oRead o)⟩
  have hMarks : ∀ᵐ o ∂P,Z o=0 ∧ VisitInitialSignedNeumann.sourceQ Λ (floor p) (o.1.2,oRead o)=0 := by
    rw [hP]
    exact seed_marks Λ hΛ
  have hC (t : ℝ) : C₀ t=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hMarks] with o ho
    change inner ℝ (U t o) (Z o)=0
    rw [ho.1,inner_zero_right]
  have hK (t : ℝ) : K t=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hMarks] with o ho
    change inner ℝ (Z o) (H t o (Z o))=0
    rw [ho.1,inner_zero_left]
  refine ⟨hMarks,fun t=>⟨hC t,hK t,?_⟩⟩
  rw [show C₀=(fun _ : ℝ=>(0:ℝ)) from funext hC,hK,mul_zero]
  exact hasDerivAt_const t _

end
end ColdStartV13.V0808TimeOriginalSeed
#assert_standard_axioms ColdStartV13.V0808TimeOriginalSeed.actual
