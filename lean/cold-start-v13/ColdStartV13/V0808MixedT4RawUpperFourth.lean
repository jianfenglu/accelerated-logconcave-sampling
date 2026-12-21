import ColdStartV13.V0808MixedT4UpperL2
import ColdStartV13.VisitActualScoreGrowth
import ColdStartV13.VisitActualArrayEnvelope
import ColdStartV13.V0808MixedT4RawUpperMoment
import ColdStartV13.V0808DirectCenteredUpperScore
import ColdStartV13.VisitSpectralWeightedTail

/-! Qualitative fourth finiteness of the genuine uncentered high U.
The high centered fourth and the linear heat reference are combined
on the original scheduled ambient measure, without a fibrewise uniform
moment assertion. -/
namespace ColdStartV13.V0808MixedT4RawUpperFourth
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped Gradient MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space lift lift_apply)
open ColdStartV13.VisitSparePhysical (basis basis_adjoint)
open ColdStartV13.VisitReducedInitialRow (paddedRows)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GainActualForwardClock ColdStartV13.QuadratureFitTransfer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.V0808MixedT4RawUpperMoment (law_hasMoment)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.HeatNoiseScore (logDensityScore)
open ColdStartV13.V0808InitialHeldSideHaar (face literal_face rootLift)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedHeldCanonicalToFace (heatRef)
open ColdStartV13.V0808DirectCenteredUpperScore (centered)
open private fourth_add_bound from ColdStartV13.VisitSpectralWeightedTail
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

private theorem root_argument (D : Inputs d) (t : ℝ) (y : D.Ambient) :
    (face D.spare y).2.1+t • D.rootMap.adjoint (face D.spare y).1 =
      y.1+t • D.rootMap.adjoint y.2 := by
  let j := D.spare
  let i := D.root
  let o := readBlock j y.2
  let R := D.rootMap
  let a := (face j y).1
  have hn : 0<D.count := by simp [Inputs.count,paddedRows]
  have hij : i≠j := fun h=>Nat.ne_of_lt hn (congrArg Fin.val h)
  have hAr : a=y.2-rootLift j o := congrArg Prod.fst (literal_face j y)
  have hFace : face j y=(a,(y.1,o)) := by rw [hAr]; exact literal_face j y
  have hZero : R.adjoint (rootLift j o)=0 := by
    ext k
    change (lift (basis i)).adjoint (lift (basis j) o) k=0
    rw [basis_adjoint,lift_apply]
    simp [basis,hij]
  have hKeep : R.adjoint a=R.adjoint y.2 := by rw [hAr,map_sub,hZero,sub_zero]
  have hX : (face j y).2.1=y.1 := congrArg (fun q : D.Erased×(X×X)=>q.2.1) hFace
  rw [hX,hKeep]

theorem reference_fourth (D : Inputs d) {E : D.Ambient≃D.Ambient} {t v : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (hMom : HasMoment (D.fullLaw E v)) :
    let J := fun y : D.Ambient=>gradient (D.heatField t (face D.spare y).1) (face D.spare y).2.1
    Continuous J ∧ Integrable (fun y=>‖J y‖^4) (D.fullLaw E v) := by
  intro J
  let r := 1-t^2
  let P := D.reference
  let : IsProbabilityMeasure P := D.reference_probability
  have hr : 0<r := by
    unfold r
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  let F := fun x : X=>Real.log (density P r x)
  obtain ⟨hC,hP⟩ := gaussian_density_contDiff_pos P hr
  have hF : ContDiff ℝ 2 F :=
    (hC.of_le (by norm_num)).log (fun x=>(hP x).ne')
  let B := fun y : D.Ambient=>y.1+t • D.rootMap.adjoint y.2
  have hB : Continuous B := continuous_fst.add
    ((D.rootMap.adjoint.continuous.comp continuous_snd).const_smul t)
  have hRead : J = fun y=> -logDensityScore P r (B y) := by
    funext y
    let a := (face D.spare y).1
    let x := (face D.spare y).2.1
    let c := t • D.rootMap.adjoint a
    have heq : x+c=B y := root_argument D t y
    have hDer : fderiv ℝ (fun u=> -F (u+c)) x= -(fderiv ℝ F (x+c)) := by
      let T : X→X := fun u=>u+c
      have hTr : HasFDerivAt T (ContinuousLinearMap.id ℝ X) x :=
        (hasFDerivAt_id x).add_const c
      have hComp := (((hF.differentiable (by norm_num) (T x)).hasFDerivAt.comp x hTr).neg).fderiv
      change fderiv ℝ (fun u=> -F (T u)) x =
        -((fderiv ℝ F (T x)).comp (ContinuousLinearMap.id ℝ X)) at hComp
      rw [ContinuousLinearMap.comp_id] at hComp
      exact hComp
    change (toDual ℝ X).symm (fderiv ℝ (fun u=> -F (u+c)) x) =
      -(toDual ℝ X).symm (fderiv ℝ F (B y))
    rw [hDer,heq,map_neg]
  have hJ : Continuous J := by
    rw [hRead]
    exact ((toDual ℝ X).symm.continuous.comp ((hF.continuous_fderiv (by norm_num)).comp hB)).neg
  obtain ⟨L,hL,hbd⟩ := VisitActualScoreGrowth.gaussian_log_score_linear_growth P hr (le_refl r)
  let K := 1 + |t| * ‖D.rootMap.adjoint‖
  have hK : 0≤K := by unfold K; positivity
  have hBnd (y : D.Ambient) : ‖B y‖≤K*‖y‖ := by
    unfold B K
    calc
      _ ≤ ‖y.1‖+‖t • D.rootMap.adjoint y.2‖ := norm_add_le _ _
      _ ≤ ‖y‖ + |t| * (‖D.rootMap.adjoint‖ * ‖y‖) := by
        rw [norm_smul,Real.norm_eq_abs]
        refine add_le_add (norm_fst_le y) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg t))
        exact (D.rootMap.adjoint.le_opNorm y.2).trans
          (mul_le_mul_of_nonneg_left (norm_snd_le y) (norm_nonneg _))
      _ = _ := by ring
  have hBound (_ : Unit) (y : D.Ambient) : ‖(‖J y‖^4)‖≤L^4*(1+‖B y‖)^4 := by
    rw [Real.norm_of_nonneg (by positivity),hRead,norm_neg,←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd r ⟨le_rfl,le_rfl⟩ _) _
  obtain ⟨dom,hDom,hD⟩ := VisitActualArrayEnvelope.uniform_polynomial_pullback hMom
    (fun (_ : Unit)=>B) (fun _ y=>‖J y‖^4) hK (by positivity : 0≤L^4) 4
    (fun _ y=>(hBnd y).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hK)) hBound
  exact ⟨hJ,hDom.mono' (hJ.norm.pow 4).aestronglyMeasurable (ae_of_all _ (fun y=>hD y ()))⟩

theorem from_centered (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hv : 10≤v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rv : D.Factor E v)
    (hW : Integrable (fun y=>‖centered D.spare rv.fullDensity (D.heatField t) (face D.spare y)‖^4)
      (D.fullLaw E v)) :
    Integrable (fun y=>‖D.highFaceMark t rv.fullDensity (face D.spare y)‖^4) (D.fullLaw E v) := by
  let μ := D.fullLaw E v
  let W := fun y : D.Ambient=>centered D.spare rv.fullDensity (D.heatField t) (face D.spare y)
  let U := D.highFaceMark t rv.fullDensity ∘ face D.spare
  let J := fun y : D.Ambient=>gradient (D.heatField t (face D.spare y).1) (face D.spare y).2.1
  have hJ : Integrable (fun y=>‖J y‖^4) μ :=
    (reference_fourth D ht (law_hasMoment D hξ hpaths ht hv E he)).2
  have hM : Measurable U :=
    (V0808MixedT4UpperL2.actual D hξ hpaths ht hv E he rv).1.measurable.comp
      (V0808InitialHeldSideHaar.face_meas D.spare)
  have hEq (y : D.Ambient) : U y=W y+J y := by
    change U y=(U y-J y)+J y
    abel
  apply ((hW.add hJ).const_mul 8).mono' (hM.norm.pow_const 4).aestronglyMeasurable
  filter_upwards with y
  change ‖‖U y‖^4‖≤8*(‖W y‖^4+‖J y‖^4)
  rw [Real.norm_of_nonneg (by positivity)]
  have hN : ‖U y‖≤‖W y‖+‖J y‖ := by rw [hEq]; exact norm_add_le _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) hN _).trans
    (fourth_add_bound (norm_nonneg _) (norm_nonneg _))

end
end ColdStartV13.V0808MixedT4RawUpperFourth
#assert_standard_axioms ColdStartV13.V0808MixedT4RawUpperFourth.reference_fourth
#assert_standard_axioms ColdStartV13.V0808MixedT4RawUpperFourth.from_centered
