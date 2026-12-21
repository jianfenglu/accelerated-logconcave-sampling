import ColdStartV13.V0808DirectT4ClockUpperRelative
import ColdStartV13.V0808DirectT4ClockLowerNativeBorel
import ColdStartV13.V0808MixedT4RawUpperMoment

/-! The high literal spare-score square is integrable on the same original
whole observed law. Both the heat term and the positive side normalizer
are constant for this spare derivative; there is no erased-side moment premise. -/
namespace ColdStartV13.V0808DirectT4ClockHighSpare
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Gradient ContDiff
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitComplementDensity (stdDensity)
open ColdStartV13.VisitPositionMixedScore (momScore momScore_eq_gradient)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (face restore rootLift leftInv)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized sideMass)
open ColdStartV13.V0808MixedT4PhysicalLower (loLog)
open ColdStartV13.V0808MixedT4NativeQ (f w original_f)
open ColdStartV13.V0808DirectT4ClockLowerNativeBorel (G log_C2)
open ColdStartV13.V0808MixedT4RawUpperMoment (law_hasMoment)
open private gaussian_log from ColdStartV13.V0808DirectT4ClockUpperRelative
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => X×X

def field (D : Inputs d) (E : D.Ambient≃D.Ambient) (t v : ℝ) (y : D.Ambient) : X :=
  let q := face D.spare y
  w D E t q.1 v q.2

set_option maxHeartbeats 2000000 in
theorem read (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hv : 10≤v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (hE : ContDiff ℝ 3 E)
    (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v) (y : D.Ambient) :
    let S : X→L[ℝ]D.Ambient := (0:X→L[ℝ]X).prod (rootLift D.spare)
    let q := face D.spare y
    field D E t v y = (toDual ℝ X).symm
      ((fderiv ℝ (fun y=>Real.log (rv.fullDensity y)) y).comp S+innerSL ℝ q.2.2) := by
  intro S q
  let F := fun y : D.Ambient=>Real.log (rv.fullDensity y)
  let R := fun o : X=>restore D.spare (q.1,(q.2.1,o))
  let b₀ : D.Ambient := (q.2.1,q.1)
  let C := D.heatField t q.1 q.2.1-Real.log (sideMass D.spare rv.fullDensity q.1)
  have hEqF := original_f D hξ hpaths hv E hE hEi rv
  have hRx : R q.2.2=y := leftInv D.spare y
  have hR : R=fun o=>b₀+S o := by
    funext o
    exact Prod.ext (add_zero q.2.1).symm rfl
  have hS : HasFDerivAt R S q.2.2 := by
    rw [hR]
    exact S.hasFDerivAt.const_add b₀
  have hF : Differentiable ℝ F :=
    (rv.fullSmooth.differentiable (by norm_num)).log (fun z=>(rv.fullPos z).ne')
  have hD : HasFDerivAt (fun o=>F (R o)) ((fderiv ℝ F y).comp S) q.2.2 := by
    have hFD := (hF (R q.2.2)).hasFDerivAt.comp q.2.2 hS
    rwa [hRx] at hFD
  have hLog : (fun o : X=>G D E t (v,q.1) (q.2.1,o)) =
      (fun o=>F (R o)+C-Real.log (stdDensity o)) := by
    funext o
    change Real.log (f D E v (R o)/sideMass D.spare (f D E v) q.1)+
      D.heatField t q.1 q.2.1-Real.log (stdDensity o)=_
    rw [←hEqF]
    have hMass : 0<sideMass D.spare rv.fullDensity q.1 := rv.sideMassPos q.1
    rw [Real.log_div (rv.fullPos (R o)).ne' hMass.ne']
    dsimp only [C,F]
    ring
  have hG := (log_C2 D hξ hpaths E ht he hE hEi (v,q.1)).differentiable (by norm_num)
  change momScore (G D E t (v,q.1)) q.2=_
  rw [momScore_eq_gradient _ _ (hG q.2),hLog]
  unfold gradient
  have hFD : HasFDerivAt (fun o : X=>F (R o)+C-Real.log (stdDensity o))
      ((fderiv ℝ F y).comp S - (-(innerSL ℝ q.2.2))) q.2.2 :=
    (hD.add_const C).sub (gaussian_log q.2.2)
  rw [hFD.fderiv,sub_neg_eq_add]

theorem linear (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hv : 10≤v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (hE : ContDiff ℝ 3 E)
    (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v) :
    ∃ K : ℝ,0≤K ∧ ∀ y,‖field D E t v y‖≤K*(1+‖y‖) := by
  obtain ⟨B,hB,hF⟩ := V0808DirectT4ClockUpperTame.actual D hξ hpaths ht hv E he rv
  let S : X→L[ℝ]D.Ambient := (0:X→L[ℝ]X).prod (rootLift D.spare)
  let L := (rootLift (d:=d) D.spare).adjoint
  let K := B*‖S‖+‖L‖
  refine ⟨K,by dsimp only [K]; positivity,fun y=>?_⟩
  let A := (fderiv ℝ (fun y=>Real.log (rv.fullDensity y)) y).comp S
  have hA : ‖A‖≤B*‖S‖*(1+‖y‖) := by
    calc
      ‖A‖ ≤ ‖fderiv ℝ (fun y=>Real.log (rv.fullDensity y)) y‖*‖S‖ := opNorm_comp_le _ _
      _ ≤ B*(1+‖y‖)*‖S‖ := mul_le_mul_of_nonneg_right (hF y) (norm_nonneg S)
      _ = _ := by ring
  have ho : ‖L y.2‖≤‖L‖*(1+‖y‖) :=
    (L.le_opNorm y.2).trans (mul_le_mul_of_nonneg_left
      ((norm_snd_le y).trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg L))
  rw [read D hξ hpaths ht hv E he hE hEi rv y]
  change ‖(toDual ℝ X).symm (A+innerSL ℝ (L y.2))‖≤_
  rw [LinearIsometryEquiv.norm_map]
  calc
    _ ≤ ‖A‖+‖L y.2‖ := by simpa only [innerSL_apply_norm] using norm_add_le A (innerSL ℝ (L y.2))
    _ ≤ B*‖S‖*(1+‖y‖)+‖L‖*(1+‖y‖) := add_le_add hA ho
    _ = _ := by dsimp only [K]; ring

set_option maxHeartbeats 1300000 in
theorem field_continuous (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hv : 10≤v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (hE : ContDiff ℝ 3 E)
    (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v) :
    Continuous (field D E t v) := by
  let F := fun y : D.Ambient=>Real.log (rv.fullDensity y)
  let S : X→L[ℝ]D.Ambient := (0:X→L[ℝ]X).prod (rootLift D.spare)
  let L := (rootLift (d:=d) D.spare).adjoint
  have hF : ContDiff ℝ 2 F := rv.fullSmooth.log (fun z=>(rv.fullPos z).ne')
  have hA : Continuous (fun y : D.Ambient=>(fderiv ℝ F y).comp S) :=
    (hF.continuous_fderiv (by norm_num)).clm_comp continuous_const
  have hL : Continuous (fun y : D.Ambient=>innerSL ℝ (L y.2)) :=
    (innerSL ℝ).continuous.comp (L.continuous.comp continuous_snd)
  have hEq : field D E t v=fun y=>(toDual ℝ X).symm ((fderiv ℝ F y).comp S+innerSL ℝ (L y.2)) :=
    funext (read D hξ hpaths ht hv E he hE hEi rv)
  rw [hEq]
  exact (toDual ℝ X).symm.continuous.comp (hA.add hL)

set_option maxHeartbeats 1400000 in
theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hv : 10≤v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (hE : ContDiff ℝ 3 E)
    (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v) :
    Measurable (field D E t v) ∧
      Integrable (fun y=>‖field D E t v y‖^2) (D.fullLaw E v) := by
  let F : D.Ambient→X := field D E t v
  let μ := D.fullLaw E v
  have hF : Measurable F := (field_continuous D hξ hpaths ht hv E he hE hEi rv).measurable
  obtain ⟨K,hK,hG⟩ := linear D hξ hpaths ht hv E he hE hEi rv
  have hN : MemLp (fun y=>‖F y‖) 2 μ := by
    refine VisitActualArrayEnvelope.polynomial_test_memLp_two
      (law_hasMoment D hξ hpaths ht hv E he) _ hF.norm.aestronglyMeasurable hK 1 (fun y=>?_)
    rw [Real.norm_of_nonneg (norm_nonneg _),pow_one]
    exact hG y
  exact ⟨hF,by
    have h := hN.integrable_norm_pow (p:=2) (by norm_num)
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using h⟩

end
end ColdStartV13.V0808DirectT4ClockHighSpare

#assert_standard_axioms ColdStartV13.V0808DirectT4ClockHighSpare.read
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockHighSpare.linear
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockHighSpare.field_continuous
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockHighSpare.actual
