import ColdStartV13.VisitCoefficientNativeCost
import ColdStartV13.VisitCoefficientStackedBochner
/-! Integrated actual coefficient-material energy from the tested positive
price only. Form-domain integrability is a consequence, not an input. -/
namespace ColdStartV13.VisitCoefficientNativeLawCost
open Finset InnerProductSpace MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitCoefficientGlobalBochner ColdStartV13.VisitCoefficientProjectedBochner
open ColdStartV13.VisitCoefficientTwoRows ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.GainAxisWeightedInverse ColdStartV13.ClockFittedAllSlots
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientMixedCosts
open ColdStartV13.VisitCoefficientNativeFieldJets ColdStartV13.VisitCoefficientHSContraction
open ColdStartV13.VisitCoefficientNativeCost ColdStartV13.VisitCoefficientStackedBochner
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientLieDivergence ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientScoreMotion
open ColdStartV13.GaussianConvolution ColdStartV13.HeatEquation ColdStartV13.ForceTestedFrechet
open ColdStartV13.RetainedWarmLikelihood
open private actual_negLogDensity_eq from ColdStartV13.HeatPositiveCurvatureDeBruijn
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {m d : ℕ}
local notation "W" => V I
local notation "Op" => W→L[ℝ]W
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "K₀" => Fin (Module.finrank ℝ X)

theorem ell_four (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1) :
    ContDiff ℝ 4 (ell μ β) := by
  let ν := ColdStartV13.RetainedWarmLikelihood.scaledPrior μ β
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (fun p : X => β • p) μ by fun_prop)).mpr inferInstance
  let P := smoothedPotential ν (√(1-β^2))
  have h0 : LipschitzWith (1:NNReal) (fderiv ℝ (fun _ : X => (0:ℝ))) := by
    have hz : fderiv ℝ (fun _ : X => (0:ℝ)) = fun _ => 0 := funext (fun _ => fderiv_const_apply _)
    rw [hz]
    exact LipschitzWith.of_dist_le_mul (fun x y => by simp)
  have hP : ContDiff ℝ 4 P := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have h := shiftedPotential_analytic ν (fun _ => 0) (a:=1) (by norm_num) contDiff_const h0
      (Real.sqrt_pos.mpr (sub_pos.mpr hb)) 0 x
    simpa only [P,zero_add] using (h.contDiffAt (n:=4))
  have he : ell μ β = fun y => -P y-log (prefactor X 1)+‖y‖^2/2 := by
    funext y
    have h := congrFun (actual_negLogDensity_eq ν (sub_pos.mpr hb)) y
    unfold ell
    change _ = -smoothedPotential ν _ y-_+_
    rw [← h,neg_neg]
  rw [he]
  exact (hP.neg.sub contDiff_const).add ((contDiff_norm_sq ℝ).div_const _)

theorem Q_two (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1) :
    ContDiff ℝ 2 (Q μ β) := by
  have hgrad : ContDiff ℝ 3 (fderiv ℝ (ell μ β)) := (ell_four μ hb).fderiv_right (by norm_num)
  have hz : ContDiff ℝ 3 (z μ β) := ((toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp hgrad).const_smul _
  exact (hz.fderiv_right (m:=2) (by norm_num)).const_smul (β⁻¹ : ℝ)

theorem fields_C2 (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1)
    (e h : Fin m→ℝ) (T : Y→W) (hT : ContDiff ℝ 2 T) (P : Y→L[ℝ]W) (F : W→Op)
    (hF : ContDiff ℝ 3 F) (i : I) :
    (∀ j,ContDiff ℝ 2 (first μ β e h T P F i j)) ∧
    (∀ k,ContDiff ℝ 2 (second μ β e T P F i k)) := by
  have hA := (hF.fderiv_right (m:=2) (by norm_num)).comp hT
  have hV := P.contDiff.comp (velocity_C2 μ hb e h)
  have hZ := (Q_two μ hb).comp (normalizedRead (d:=d) β e).contDiff
  refine ⟨fun j => (readEntry i j).contDiff.comp (hA.clm_apply hV),?_⟩
  intro k
  let pr := (EuclideanSpace.proj i : W→L[ℝ]ℝ)
  let ev := ContinuousLinearMap.apply ℝ X ((stdOrthonormalBasis ℝ X) k)
  have hs := (P.comp (lift e)).contDiff.comp (ev.contDiff.comp hZ)
  exact pr.contDiff.comp (((hF.of_le (by norm_num)).comp hT).clm_apply hs)

set_option maxHeartbeats 800000 in
theorem actual (μ : Measure X) [IsProbabilityMeasure μ] {β p χ : ℝ} (hb : 0<β) (hp : 0≤p)
    (hβ : β^2=p/(1+p)) (hχ : 0<χ) (e h : Fin m→ℝ) (he : (∑ i,e i^2)=β^2)
    (hperp : (∑ i,e i*h i)=0) (hspeed : (∑ i,h i^2)≤χ^2)
    (T : Y→W) (hT : ContDiff ℝ 2 T) (P : Y→L[ℝ]W) (hP : ‖P‖≤1)
    (F : W→Op) (hF : ContDiff ℝ 3 F) (B : I→Y→ℝ) (hB : ∀ i,ContDiff ℝ 1 (B i))
    (hc : ∀ y j,fderiv ℝ T y (P.adjoint (basisDir j))=P (P.adjoint (basisDir j)))
    (hh : ∀ y (v : X),fderiv ℝ T y (lift h v)=P (lift h v)) (G : Y→ℝ) :
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let w := velocity μ β e h
    let H := P.comp (lift h)
    let M := P.comp (lift e)
    let dB := fun i y=>fderiv ℝ (B i) y (w y)
    let U := fun i y=>dB i y-rowAdjoint (arrayV μ β e) (correctedRow μ β e h (Nrow T P F i)) y
    Integrable G law →
    (∀ y,(∑ i,(dB i y)^2)+evaluate F (T y) H M (z μ β (normalizedRead β e y))
      (Q μ β (normalizedRead β e y)) (1+p) χ≤G y) →
    Integrable (fun y=>∑ i,(U i y)^2) law ∧ (∫ y,(∑ i,(U i y)^2) ∂law)≤3*∫ y,G y ∂law := by
  intro law w H M dB U hG hGy
  let C := cols P.adjoint (EuclideanSpace.basisFun I ℝ)
  let D := cols (lift (d:=d) h) (stdOrthonormalBasis ℝ X)
  let f := first μ β e h T P F
  let g := second μ β e T P F
  have hb' : β^2<1 := by rw [hβ];apply (div_lt_one₀ (by linarith)).mpr;linarith
  have hP2 : ‖P.adjoint‖^2≤(1:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hP) 2
  have hC (v : I→ℝ) := (cols_norm P.adjoint (EuclideanSpace.basisFun I ℝ) v).trans
    (mul_le_mul_of_nonneg_right hP2 (sum_nonneg (fun _ _=>sq_nonneg _)))
  have hD (v : K₀→ℝ) := (cols_norm (lift (d:=d) h) (stdOrthonormalBasis ℝ X) v).trans
    (mul_le_mul_of_nonneg_right ((lift_op (d:=d) h).trans hspeed) (sum_nonneg (fun _ _=>sq_nonneg _)))
  have hfc (i) := fields_C2 μ hb' e h T hT P F hF i
  have hdb (i : I) : Continuous (dB i) := ((hB i).continuous_fderiv (by norm_num)).clm_apply (velocity_C2 μ hb' e h).continuous
  have hh' (y : Y) : (∑ i,((dB i y)^2+cost C (1+p) 1 (f i) y+cost D (1+p) χ (g i) y))≤G y := by
    have h := two_costs μ hb' e h hperp T (hT.differentiable (by norm_num)) P hP F (hF.of_le (by norm_num)) y (hc y) (hh y) (1+p) χ
    change (∑ i,(cost C (1+p) 1 (f i) y+cost D (1+p) χ (g i) y))≤_ at h
    have h0 := (add_le_add (le_refl (∑ i,(dB i y)^2)) h).trans (hGy y)
    simpa only [sum_add_distrib,add_assoc] using h0
  obtain ⟨hi,hp'⟩ := actual_stack μ hb hp hβ e he C D 1 χ one_pos hχ hC hD f g dB
    (fun i=>(hfc i).1) (fun i=>(hfc i).2) hdb G hG hh'
  have hR (i : I) : correctedRow μ β e h (Nrow T P F i)=assemble C (f i)-assemble D (g i) := by
    funext y
    exact exact_fields μ hb' e h T (hT.differentiable (by norm_num)) P F (hF.differentiable (by norm_num))
      i y (hh y (z μ β (normalizedRead β e y)))
  dsimp only [U]
  simp_rw [hR]
  exact ⟨hi,hp'⟩
end
end ColdStartV13.VisitCoefficientNativeLawCost
#print axioms ColdStartV13.VisitCoefficientNativeLawCost.Q_two
#print axioms ColdStartV13.VisitCoefficientNativeLawCost.actual
