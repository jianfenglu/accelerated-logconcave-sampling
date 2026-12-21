import ColdStartV13.GainHeatWeightedEnergy
import ColdStartV13.GainHeatReactionEnergy

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology NNReal
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.RelativeDeBruijn ColdStartV13.FisherSpatialCalculus
open ColdStartV13.GainHeatHessian ColdStartV13.GainHeatTilt
open ColdStartV13.GainHeatWeightedEnergy ColdStartV13.GainHeatReactionEnergy
open ColdStartV13.WeightedRowBochner
open ColdStartV13.GaussianConvolution ColdStartV13.GaussianObservation
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open private potential_contDiff partial_contDiff from ColdStartV13.GaussianSobolev
open ColdStartV13.V13PosteriorForce (observationHessian)

namespace ColdStartV13.GainHeatRadiusBound

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem hessEntry_eq_bilin {P : V ι→ℝ} (hP : ContDiff ℝ 2 P) (y u v : V ι) :
    hessEntry P u v y = fderiv ℝ (fderiv ℝ P) y u v := by
  let ev := ContinuousLinearMap.apply ℝ ℝ u
  have hd := ((hP.fderiv_right (m:=1) (by norm_num)).differentiable_one y).hasFDerivAt
  have he := congrArg (fun p : V ι→L[ℝ]ℝ => p v) (ev.hasFDerivAt.comp y hd).fderiv
  change hessEntry P u v y = fderiv ℝ (fderiv ℝ P) y v u at he
  rw [he]
  exact (hP.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)).eq v u

set_option maxHeartbeats 1600000 in
/-- True center-plus-radius transport of the force Jacobian has a
dimension-free output-tested HS estimate at every positive gain.
The signed radius term is not bounded separately pointwise: it is
combined by the heat identity into the weighted adjoint before L². -/
theorem v13_gain_radius_transport_tested_hs
    {U : V ι→ℝ} {κ a r t : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (ht : 0 < t) (ht1 : t < 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (x w : V ι) :
    let F := scaledPotential U a
    let μ := gibbs F
    let s := Real.sqrt (1-t^2)
    let ρ := r*s
    let c := r*t
    let y := fun z => x+c • z
    let P := smoothedPotential μ ρ
    let H := fun i : ι => hessEntry P w (basisDir i)
    let ν := (linearObservationJoint μ x r t s).fst
    let D := fun i z =>
      (-r*t/s)*deriv (fun b => inner ℝ w (fderiv ℝ (meanForce μ F b) (y z) (basisDir i))) ρ +
        directional (H i) (r • z+c • (-r • meanForce μ F ρ (y z))) (y z)
    (∀ i, Integrable (fun z => (D i z)^2) ν) ∧
    (∑ i, ∫ z, (D i z)^2 ∂ν) ≤
      ((2/t^2)*((1+c^2*a)*(c^2*(64*a/ρ^2))+c^4*(2304*a/ρ^4)) +
        (8*r^4*t^2)*a^3) * ∫ z, observationHessian F ρ (y z) w ∂ν := by
  intro F μ s ρ c y P H ν D
  let W := tiltPotential P x c
  let K := (1+c^2*a)*(c^2*(64*a/ρ^2))+c^4*(2304*a/ρ^4)
  let A := fun i z => divergence W (tiltGrad (H i) x c) z
  let C := fun i z => ∑ j : ι, hessEntry P w (basisDir j) (y z)*hessEntry P (basisDir i) (basisDir j) (y z)
  let Q := fun z => observationHessian F ρ (y z) w
  have hs : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hsv : s^2+t^2=1 := by dsimp [s]; rw [Real.sq_sqrt (by nlinarith)]; ring
  have hs1 : s ≤ 1 := by nlinarith
  have hρ : 0 < ρ := mul_pos hr hs
  have hρ1 : ρ ≤ 1 := (mul_le_mul_of_nonneg_left hs1 hr.le).trans (by simpa using hr1)
  have hA := v13_gain_heat_adjoint_tested_energy hk ha hr hρ1 hs hsv hU hsc hLip x₀ hmode x w
  change (∀ i, Integrable (fun z => (A i z)^2) ν) ∧
    (∑ i, ∫ z, (A i z)^2 ∂ν) ≤ K * ∫ z, Q z ∂ν at hA
  obtain ⟨hAI,hAB⟩ := hA
  obtain ⟨hPr,hPbounds,_⟩ := ColdStartV13.SmoothGibbsCurvature.v13_normalized_posterior_curvature
    hk ha hρ hρ1 hsc (hU.differentiable one_ne_zero) hLip x₀ hmode
  let _ : IsProbabilityMeasure μ := hPr
  let _ : IsProbabilityMeasure (linearObservationJoint μ x r t s) := scalarObservation_probability μ x hr t s
  let _ : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (linearObservationJoint μ x r t s).fst)
  have hP : ContDiff ℝ 2 P := smoothedPotential_contDiff μ hρ
  have hPc : ContDiff ℝ 3 P := by
    have hJ := ColdStartV13.HeatMomentJoint.smoothed_potential_joint_contDiffOn μ 3
    have hC : ContDiff ℝ 3 (fun z : V ι => (ρ,z)) := contDiff_const.prodMk contDiff_id
    have hM : MapsTo (fun z : V ι => (ρ,z)) Set.univ
        (ColdStartV13.HeatMomentJoint.positiveVariance (V ι)) := fun _ _ => hρ
    exact contDiffOn_univ.mp (hJ.comp hC.contDiffOn hM)
  have hy : Continuous y := by unfold y; fun_prop
  have hHc (v u : V ι) : Continuous (hessEntry P v u) := by
    have hC := directional_contDiff (n:=2) (by convert hPc using 1; norm_num) v
    exact (directional_contDiff (n:=1) (by convert hC using 1; norm_num) u).continuous
  have hQlo (z : V ι) : 0 ≤ Q z :=
    (show 0 ≤ a/(κ+a)*‖w‖^2 by positivity).trans (hPbounds (y z) w).1
  have hQhi (z : V ι) : Q z ≤ a*‖w‖^2 := (hPbounds (y z) w).2
  have hQI : Integrable Q ν := by
    have hc : Continuous Q := by
      have he : Q = (hessEntry P w w) ∘ y := by
        funext z
        exact (hessEntry_eq_bilin hP (y z) w w).symm
      rw [he]
      exact (hHc w w).comp hy
    exact Integrable.of_bound hc.aestronglyMeasurable (a*‖w‖^2)
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hQlo z)]; exact hQhi z)
  have hCpt (z : V ι) : (∑ i, (C i z)^2) ≤ a^3*Q z := by
    unfold C
    simp_rw [hessEntry_eq_bilin hP]
    exact tested_hessian_square_reaction_le hP (show 0 ≤ a/(κ+a) by positivity) ha.le hPbounds (y z) w
  have hCI (i : ι) : Integrable (fun z => (C i z)^2) ν := by
    have hc : Continuous (C i) := continuous_finsetSum univ fun j _ =>
      ((hHc w (basisDir j)).comp hy).mul ((hHc (basisDir i) (basisDir j)).comp hy)
    apply Integrable.of_bound (hc.pow 2).aestronglyMeasurable (a^3*(a*‖w‖^2))
    exact ae_of_all _ fun z => by
      change ‖(C i z)^2‖ ≤ a^3*(a*‖w‖^2)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (Finset.single_le_sum (fun i _ => sq_nonneg (C i z)) (mem_univ i)).trans
        ((hCpt z).trans (mul_le_mul_of_nonneg_left (hQhi z) (by positivity)))
  have hCInt : (∑ i, ∫ z, (C i z)^2 ∂ν) ≤ a^3 * ∫ z, Q z ∂ν := by
    rw [← integral_finsetSum univ (fun i _ => hCI i),← integral_const_mul]
    exact integral_mono (integrable_finsetSum univ (fun i _ => hCI i)) (hQI.const_mul _) hCpt
  have hD (i : ι) (z : V ι) : D i z = A i z / t + (2*r^2*t)*C i z :=
    v13_radius_transport_tilted_divergence hk ha hr ht ht1 hU hsc hLip x₀ hmode x z w (basisDir i)
  have hPoint (i : ι) (z : V ι) : (D i z)^2 ≤ (2/t^2)*(A i z)^2+(8*r^4*t^2)*(C i z)^2 := by
    rw [hD]
    have he₁ : (2/t^2)*(A i z)^2 = 2*(A i z/t)^2 := by field_simp
    have he₂ : (8*r^4*t^2)*(C i z)^2 = 2*((2*r^2*t)*C i z)^2 := by ring
    rw [he₁,he₂]
    nlinarith [sq_nonneg (A i z/t-(2*r^2*t)*C i z)]
  have hDom (i : ι) : Integrable
      (fun z => (2/t^2)*(A i z)^2+(8*r^4*t^2)*(C i z)^2) ν :=
    ((hAI i).const_mul _).add ((hCI i).const_mul _)
  have hDI (i : ι) : Integrable (fun z => (D i z)^2) ν := by
    have hmA : AEStronglyMeasurable (A i) ν := by
      have hc : ContDiff ℝ 3 (H i) := by
        have h4 : ContDiff ℝ 5 P := by
          have hJ := ColdStartV13.HeatMomentJoint.smoothed_potential_joint_contDiffOn μ 5
          have hC : ContDiff ℝ 5 (fun z : V ι => (ρ,z)) := contDiff_const.prodMk contDiff_id
          have hM : MapsTo (fun z : V ι => (ρ,z)) Set.univ
              (ColdStartV13.HeatMomentJoint.positiveVariance (V ι)) := fun _ _ => hρ
          exact contDiffOn_univ.mp (hJ.comp hC.contDiffOn hM)
        have hφ := directional_contDiff (n:=4) (by convert h4 using 1; norm_num) w
        exact directional_contDiff (n:=3) (by convert hφ using 1; norm_num) (basisDir i)
      have hy3 : ContDiff ℝ 3 y := by unfold y; fun_prop
      have hCc : ContDiff ℝ (2+1) (fun z => H i (x+c • z)) := by
        have hcc : ContDiff ℝ 3 (fun z => H i (x+c • z)) := hc.comp hy3
        convert hcc using 1
        norm_num
      have hUj (j : ι) : ContDiff ℝ 2 (tiltGrad (H i) x c j) :=
        directional_contDiff (n:=2) hCc (basisDir j)
      have hW2 : ContDiff ℝ 2 W := by
        unfold W tiltPotential
        exact potential_contDiff.add (hP.comp (hy3.of_le (by norm_num)))
      have hh : Continuous (A i) := continuous_finsetSum univ fun j _ =>
        (((partial_contDiff (k:=1) hW2 j).continuous).mul (hUj j).continuous).sub
          ((partial_contDiff (k:=1) (hUj j) j).continuous)
      exact hh.aestronglyMeasurable
    have hmC : Continuous (C i) := continuous_finsetSum univ fun j _ =>
      ((hHc w (basisDir j)).comp hy).mul ((hHc (basisDir i) (basisDir j)).comp hy)
    have hm : AEStronglyMeasurable (fun z => (D i z)^2) ν := by
      simp_rw [hD]
      simp only [div_eq_inv_mul]
      exact ((hmA.const_mul t⁻¹).add (hmC.aestronglyMeasurable.const_mul _)).pow 2
    exact (hDom i).mono' hm (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPoint i z)
  refine ⟨hDI,?_⟩
  have hInt (i : ι) : (∫ z, (D i z)^2 ∂ν) ≤
        (2/t^2)*(∫ z, (A i z)^2 ∂ν)+(8*r^4*t^2)*(∫ z, (C i z)^2 ∂ν) := by
    have hi := integral_mono (hDI i) (hDom i) (hPoint i)
    rwa [integral_add ((hAI i).const_mul _) ((hCI i).const_mul _),integral_const_mul,integral_const_mul] at hi
  have hh := sum_le_sum (s:=univ) fun i _ => hInt i
  simp only [sum_add_distrib,← mul_sum] at hh
  refine hh.trans ?_
  exact (add_le_add
    (mul_le_mul_of_nonneg_left hAB (by positivity))
    (mul_le_mul_of_nonneg_left hCInt (by positivity))).trans_eq (by ring)

end
end ColdStartV13.GainHeatRadiusBound
