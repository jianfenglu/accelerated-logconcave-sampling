import ColdStartV13.VisitHeatJointLogTransport
import ColdStartV13.ForceMixing
import ColdStartV13.HeatFlowVelocity
namespace ColdStartV13.VisitInitialReferencePDE
open MeasureTheory ProbabilityTheory InnerProductSpace Set
open ColdStartV13.VisitAmbientGainPDE ColdStartV13.VisitHeatJointLogTransport ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTranslatedReference
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitComplementDensity
open ColdStartV13.HeatEquation ColdStartV13.FisherHeatPointwise
open scoped Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 680000
def center {d n : ℕ} (J : Space d→L[ℝ]ArraySpace n d) (t : ℝ) (z : State d n) := z.1 + t • J.adjoint z.2
def arrayVel {d n : ℕ} (f : Space d→ℝ) (J : Space d→L[ℝ]ArraySpace n d) (t : ℝ) (z : State d n) :=
  J (gradient f (center J t z))
def initVel {d n : ℕ} (f : Space d→ℝ) (J : Space d→L[ℝ]ArraySpace n d) (t : ℝ) (z : State d n) : State d n :=
  (0,arrayVel f J t z)
def rdens {d n : ℕ} (P : Measure (Space d)) (J : Space d→L[ℝ]ArraySpace n d) (t : ℝ) :=
  ref P (1-t^2) (t • J.adjoint)

theorem center_diff {d n : ℕ} (J : Space d→L[ℝ]ArraySpace n d) (t : ℝ) :
    Differentiable ℝ (center J t) :=
  differentiable_fst.add ((J.adjoint.differentiable.comp differentiable_snd).const_smul t)
theorem init_div {d n : ℕ} (J : Space d→L[ℝ]ArraySpace n d)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ (Space d)) (t : ℝ)
    (f : Space d→ℝ) (hf : ContDiff ℝ 2 f) (x : Space d) (A : ArraySpace n d) :
    div (initVel f J t) (x,A) = t * div (gradient f) (center J t (x,A)) := by
  let y := center J t (x,A)
  let H := fderiv ℝ (gradient f) y
  have hb : Differentiable ℝ (arrayVel f J t) :=
    J.differentiable.comp ((grad_diff hf).comp (center_diff J t))
  have hA : HasFDerivAt (fun Z : ArraySpace n d => center J t (x,Z)) (t • J.adjoint) A :=
    (J.adjoint.hasFDerivAt.const_smul t).const_add x
  have ha : HasFDerivAt (fun Z => arrayVel f J t (x,Z)) (J.comp (H.comp (t • J.adjoint))) A :=
    by
    have hg : HasFDerivAt (gradient f) H (center J t (x,A)) := (grad_diff hf y).hasFDerivAt
    have hh := hg.comp A hA
    have hJ' : HasFDerivAt J J (gradient f y) := J.hasFDerivAt
    exact hJ'.comp A hh
  have hd := full_div (arrayVel f J t) hb x A
  change div (fun z => ((0:Space d),arrayVel f J t z)) (x,A) = _
  rw [hd,div,ha.fderiv]
  change LinearMap.trace ℝ _ (J.toLinearMap.comp (H.comp (t • J.adjoint)).toLinearMap) = _
  rw [LinearMap.trace_comp_comm']
  have he : (H.comp (t • J.adjoint)).toLinearMap.comp J.toLinearMap = t • H.toLinearMap := by
    apply LinearMap.ext; intro z
    change H (t • (J.adjoint.comp J) z) = t • H z
    rw [hJ,ContinuousLinearMap.id_apply,map_smul]
  rw [he,map_smul]
  rfl
theorem ref_spatial {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P]
    (J : Space d→L[ℝ]ArraySpace n d) (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ (Space d)) (t : ℝ)
    (ht : 0<1-t^2) (x : Space d) (A : ArraySpace n d) :
    let f := logDensity P (1-t^2)
    let y := center J t (x,A)
    fderiv ℝ (Real.log ∘ rdens P J t) (x,A) (initVel f J t (x,A)) =
      t * fderiv ℝ f y (gradient f y) - fderiv ℝ f y (J.adjoint A) := by
  intro f y
  let b := J (gradient f y)
  have hpos := (gaussian_density_contDiff_pos P ht).2
  have he : (Real.log ∘ rdens P J t) = fun z => f (center J t z) + Real.log (stdDensity z.2) := by
    funext z
    exact Real.log_mul (hpos _).ne' (stdDensity_pos _).ne'
  let C : State d n→L[ℝ] Space d := ContinuousLinearMap.fst ℝ _ _ +
    (t • J.adjoint).comp (ContinuousLinearMap.snd ℝ _ _)
  have hC : HasFDerivAt (center J t) C (x,A) := C.hasFDerivAt
  have hf := (logDensity_contDiff P ht 2).differentiable (by norm_num)
  have hG := (stdDensity_contDiff (E:=ArraySpace n d)).log (fun z => (stdDensity_pos z).ne')
  have hD := (((hf y).hasFDerivAt.comp (x,A) hC).add
    (((hG.differentiable (by norm_num) A).hasFDerivAt).comp (x,A) hasFDerivAt_snd)).fderiv
  change fderiv ℝ (fun z => f (center J t z) + Real.log (stdDensity z.2)) (x,A) = _ at hD
  rw [he,hD]
  change fderiv ℝ f y (0+t • J.adjoint b) + fderiv ℝ (fun Z => Real.log (stdDensity Z)) A b = _
  have hi : J.adjoint b = gradient f y := DFunLike.congr_fun hJ _
  rw [zero_add,hi,map_smul,log_std_fderiv,smul_eq_mul]
  have heq : ⟪A,b⟫_ℝ = fderiv ℝ f y (J.adjoint A) := by
    rw [← inner_gradient_left]
    exact (J.adjoint_inner_left _ _).symm.trans (real_inner_comm _ _)
  rw [heq]; ring

theorem initial_reference_continuity {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P]
    (J : Space d→L[ℝ]ArraySpace n d) (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ (Space d)) (t : ℝ)
    (ht : 0<1-t^2) (z : State d n) :
    let f := logDensity P (1-t^2)
    let b := initVel f J t
    HasDerivAt (fun s => Real.log (rdens P J s z))
      (-div b z - fderiv ℝ (Real.log ∘ rdens P J t) z (b z)) t := by
  obtain ⟨x,A⟩ := z
  intro f b
  have hd := log_heat_chain P t ht x (J.adjoint A)
  have h := hd.add_const (Real.log (stdDensity A))
  change HasDerivAt _ (-div (initVel f J t) (x,A) - _) _
  rw [init_div J hJ t f (logDensity_contDiff P ht 2),ref_spatial P J hJ t ht x A]
  have hh : -t*(div (gradient f) (center J t (x,A)) + fderiv ℝ f (center J t (x,A)) (gradient f (center J t (x,A)))) +
      fderiv ℝ f (center J t (x,A)) (J.adjoint A) = -(t*div (gradient f) (center J t (x,A))) -
        (t*fderiv ℝ f (center J t (x,A)) (gradient f (center J t (x,A))) - fderiv ℝ f (center J t (x,A)) (J.adjoint A)) := by ring
  rw [← hh]
  apply h.congr_of_eventuallyEq
  have hnear : ∀ᶠ s : ℝ in 𝓝 t, 0 < 1-s^2 := (continuous_const.sub (continuous_id.pow 2)).continuousAt.eventually (lt_mem_nhds ht)
  filter_upwards [hnear] with s hs
  exact Real.log_mul ((gaussian_density_contDiff_pos P hs).2 _).ne' (stdDensity_pos A).ne'

end
end ColdStartV13.VisitInitialReferencePDE
#print axioms ColdStartV13.VisitInitialReferencePDE.initial_reference_continuity
