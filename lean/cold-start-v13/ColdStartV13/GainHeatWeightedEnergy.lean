import ColdStartV13.GainHeatTiltCoordinates
import ColdStartV13.GainHeatSpatialEnergy
import ColdStartV13.GainHeatObservationTails
import ColdStartV13.WeightedBochnerOperator

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology NNReal
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.RelativeDeBruijn ColdStartV13.FisherSpatialCalculus
open ColdStartV13.GainHeatHessian ColdStartV13.GainHeatTilt ColdStartV13.GainHeatTiltLaw
open ColdStartV13.GainHeatTiltCoordinates ColdStartV13.GainHeatSpatialEnergy
open ColdStartV13.GainHeatObservationTails ColdStartV13.WeightedBochnerOperator
open ColdStartV13.WeightedRowBochner
open ColdStartV13.GaussianConvolution ColdStartV13.GaussianObservation
open ColdStartV13.GibbsCurvature ColdStartV13.HeatMomentJoint
open ColdStartV13.V13PosteriorForce (observationHessian)
open private potential_contDiff partial_contDiff from ColdStartV13.GaussianSobolev

namespace ColdStartV13.GainHeatWeightedEnergy

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem single_square_le_sum (x : ι→ℝ) (i : ι) :
    (x i)^2 ≤ ∑ j, (x j)^2 := Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)

private theorem norm_le_one_add_square (x : ℝ) : ‖x‖ ≤ 1+x^2 := by
  rw [Real.norm_eq_abs,← sq_abs]
  nlinarith [sq_nonneg (|x| - 1)]

set_option maxHeartbeats 2400000 in
/-- In the exact tilted observation law, untruncated weighted heat adjoints
of the actual tested Hessian have a dimension-free square-energy bound.
The expectation of the physical positive Hessian price is kept explicit. -/
theorem v13_gain_heat_adjoint_tested_energy
    {U : V ι→ℝ} {κ a r g s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hρ1 : r*s ≤ 1)
    (hs : 0 < s) (hvar : s^2+g^2=1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (x w : V ι) :
    let F := scaledPotential U a
    let μ := gibbs F
    let ρ := r*s
    let c := r*g
    let P := smoothedPotential μ ρ
    let W := tiltPotential P x c
    let H := fun i : ι => hessEntry P w (basisDir i)
    let ν := (linearObservationJoint μ x r g s).fst
    (∀ i, Integrable (fun z => (divergence W (tiltGrad (H i) x c) z)^2) ν) ∧
    (∑ i, ∫ z, (divergence W (tiltGrad (H i) x c) z)^2 ∂ν) ≤
      ((1+c^2*a)*(c^2*(64*a/ρ^2)) + c^4*(2304*a/ρ^4)) *
        ∫ z, observationHessian F ρ (x+c • z) w ∂ν := by
  intro F μ ρ c P W H ν
  let L := 1+c^2*a
  let S₂ := 64*a/ρ^2
  let S₃ := 2304*a/ρ^4
  let Q := fun z => observationHessian F ρ (x+c • z) w
  let A := fun i => tiltGrad (H i) x c
  let p := gibbs W
  have hρ : 0 < ρ := mul_pos hr hs
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hS₂ : 0 ≤ S₂ := by dsimp [S₂]; positivity
  have hS₃ : 0 ≤ S₃ := by dsimp [S₃]; positivity
  obtain ⟨hPr,hHP,_⟩ := ColdStartV13.SmoothGibbsCurvature.v13_normalized_posterior_curvature
    hk ha hρ hρ1 hsc (hU.differentiable one_ne_zero) hLip x₀ hmode
  let _ : IsProbabilityMeasure μ := hPr
  obtain ⟨hν,hZ⟩ := gain_tilted_observation_eq_gibbs μ x hr hs hvar
  change ν = p at hν
  let _ : IsProbabilityMeasure p := gibbs_probability hZ
  have hAff (n : WithTop ℕ∞) : ContDiff ℝ n (fun z : V ι => x+c • z) := by fun_prop
  have hP : ContDiff ℝ 5 P := by
    have hJ := smoothed_potential_joint_contDiffOn μ 5
    have hJ₀ : ContDiff ℝ 5 (fun z : V ι => (ρ,z)) := contDiff_const.prodMk contDiff_id
    have hMap : MapsTo (fun z : V ι => (ρ,z)) Set.univ (positiveVariance (V ι)) := fun _ _ => hρ
    exact contDiffOn_univ.mp (hJ.comp hJ₀.contDiffOn hMap)
  have hP2 : ContDiff ℝ 2 P := hP.of_le (by norm_num)
  have hW : ContDiff ℝ 2 W := potential_contDiff.add (hP2.comp (hAff 2))
  have hHH (v : V ι) : ContDiff ℝ 3 (hessEntry P w v) := by
    have h₁ : ContDiff ℝ 4 (directional P w) :=
      directional_contDiff (n:=4) (by convert hP using 1; norm_num) w
    exact directional_contDiff (n:=3) (by convert h₁ using 1; norm_num) v
  have hA (i j : ι) : ContDiff ℝ 2 (A i j) := by
    have h : ContDiff ℝ 3 (fun z => H i (x+c • z)) := (hHH (basisDir i)).comp (hAff 3)
    have h' : ContDiff ℝ (2+1) (fun z => H i (x+c • z)) := by convert h using 1; norm_num
    exact directional_contDiff (n:=2) h' (basisDir j)
  have hQlo (z : V ι) : 0 ≤ Q z :=
    (show 0 ≤ a/(κ+a)*‖w‖^2 by positivity).trans (hHP (x+c • z) w).1
  have hQhi (z : V ι) : Q z ≤ a*‖w‖^2 := (hHP (x+c • z) w).2
  have hQ : Continuous Q := by
    have hQalt : Q = fun z => hessEntry P w w (x+c • z) := by
      funext z
      let ev := ContinuousLinearMap.apply ℝ ℝ w
      have hd := ((hP2.fderiv_right (m:=1) (by norm_num)).differentiable_one (x+c • z)).hasFDerivAt
      have heq := congrArg (fun p : V ι→L[ℝ]ℝ => p w) (ev.hasFDerivAt.comp (x+c • z) hd).fderiv
      exact heq.symm
    rw [hQalt]
    exact (hHH w).continuous.comp (hAff 0).continuous
  have hQI : Integrable Q p := Integrable.of_bound hQ.aestronglyMeasurable (a*‖w‖^2)
    (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hQlo z)]; exact hQhi z)
  let D₂ := fun z => ∑ i : ι, ∑ j : ι, (A i j z)^2
  let D₃ := fun z => ∑ i : ι, ∑ j : ι, ∑ k : ι, (partialD k (A i j) z)^2
  have hD₂ (z : V ι) : D₂ z ≤ (c^2*S₂)*Q z := by
    have hb := (v13_tested_hessian_spatial_energies hk ha hρ hρ1 hU hsc hLip x₀ hmode
      (x+c • z) w).1
    change (∑ i : ι, ∑ j : ι, (directional (H i) (basisDir j) (x+c • z))^2) ≤ S₂*Q z at hb
    have hE (i j : ι) : A i j z = c*directional (H i) (basisDir j) (x+c • z) :=
      tiltGrad_affine ((hHH _).differentiable (by norm_num)) x z c j
    unfold D₂
    simp_rw [hE,mul_pow,← mul_sum]
    exact (mul_le_mul_of_nonneg_left hb (sq_nonneg c)).trans_eq (by ring)
  have hD₃ (z : V ι) : D₃ z ≤ (c^4*S₃)*Q z := by
    have hb := (v13_tested_hessian_spatial_energies hk ha hρ hρ1 hU hsc hLip x₀ hmode
      (x+c • z) w).2
    change (∑ i : ι, ∑ j : ι, ∑ k : ι,
      (directional (directional (H i) (basisDir j)) (basisDir k) (x+c • z))^2) ≤ S₃*Q z at hb
    have hE (i j k : ι) : partialD k (A i j) z =
      c^2*directional (directional (H i) (basisDir j)) (basisDir k) (x+c • z) :=
      tiltGrad_deriv_affine ((hHH _).of_le (by norm_num)) x z c j k
    unfold D₃
    simp_rw [hE,mul_pow,← mul_sum]
    rw [show (c^2)^2 = c^4 by ring]
    exact (mul_le_mul_of_nonneg_left hb (show 0 ≤ c^4 by positivity)).trans_eq (by ring)
  let K₂ := (c^2*S₂)*(a*‖w‖^2)
  let K₃ := (c^4*S₃)*(a*‖w‖^2)
  let B := 1+K₂+K₃+L
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂,c,S₂]; positivity
  have hK₃ : 0 ≤ K₃ := by dsimp [K₃,c,S₃]; positivity
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hA₂ (i j : ι) (z : V ι) : (A i j z)^2 ≤ K₂ := calc
    _ ≤ D₂ z := (single_square_le_sum (fun k => A i k z) j).trans
      (Finset.single_le_sum (fun i _ => sum_nonneg fun j _ => sq_nonneg (A i j z)) (mem_univ i))
    _ ≤ K₂ := (hD₂ z).trans (mul_le_mul_of_nonneg_left (hQhi z) (by positivity))
  have hA₃ (i j k : ι) (z : V ι) : (partialD k (A i j) z)^2 ≤ K₃ := calc
    _ ≤ D₃ z := ((single_square_le_sum (fun l => partialD l (A i j) z) k).trans
      (Finset.single_le_sum (fun j _ => sum_nonneg fun l _ => sq_nonneg (partialD l (A i j) z)) (mem_univ j))).trans
      (Finset.single_le_sum (fun i _ => sum_nonneg fun j _ => sum_nonneg fun l _ =>
        sq_nonneg (partialD l (A i j) z)) (mem_univ i))
    _ ≤ K₃ := (hD₃ z).trans (mul_le_mul_of_nonneg_left (hQhi z) (by positivity))
  have hA0 (i j : ι) (z : V ι) : ‖A i j z‖ ≤ B :=
    (norm_le_one_add_square _).trans (by dsimp [B]; linarith [hA₂ i j z])
  have hA1 (i j k : ι) (z : V ι) : ‖partialD k (A i j) z‖ ≤ B :=
    (norm_le_one_add_square _).trans (by dsimp [B]; linarith [hA₃ i j k z])
  have hβ : 0 ≤ a/(κ+a) := by positivity
  have hWl (j : ι) : LipschitzWith (⟨L,hL⟩ : ℝ≥0) (partialD j W) :=
    tiltPotential_score_lipschitz hP2 hβ ha.le hHP x c j
  have hS (j : ι) : MemLp (partialD j W) 2 p :=
    gain_tilted_observation_lipschitz_memLp μ x hr hs hvar (hWl j)
  have hW2 (i j : ι) (z : V ι) : ‖partialD i (partialD j W) z‖ ≤ B := by
    have hb : ‖basisDir i‖ = 1 := by simp [basisDir]
    unfold partialD
    refine ((fderiv ℝ (partialD j W) z).le_opNorm _).trans ?_
    rw [hb,mul_one]
    have hn : ‖fderiv ℝ (partialD j W) z‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ (hWl j)
    exact hn.trans (by dsimp [B]; linarith)
  let E := fun i (z : V ι) => L*(∑ j, (A i j z)^2) + ∑ j, ∑ k, (partialD k (A i j) z)^2
  have hE (i : ι) : Integrable (E i) p := by
    have hD (j k : ι) : Continuous (partialD k (A i j)) :=
      (partial_contDiff (k:=1) (hA i j) k).continuous
    have hEc : Continuous (E i) :=
      (continuous_const.mul (continuous_finsetSum univ fun j _ => (hA i j).continuous.pow 2)).add
      (continuous_finsetSum univ fun j _ => continuous_finsetSum univ fun k _ => (hD j k).pow 2)
    apply Integrable.of_bound hEc.aestronglyMeasurable (L*K₂+K₃)
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (show 0 ≤ E i z from by unfold E; positivity)]
      have hE2 : (∑ j, (A i j z)^2) ≤ K₂ :=
        (Finset.single_le_sum (fun i _ => sum_nonneg fun j _ => sq_nonneg (A i j z)) (mem_univ i)).trans
          ((hD₂ z).trans (mul_le_mul_of_nonneg_left (hQhi z) (by positivity)))
      have hE3 : (∑ j, ∑ k, (partialD k (A i j) z)^2) ≤ K₃ :=
        (Finset.single_le_sum (fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
          sq_nonneg (partialD k (A i j) z)) (mem_univ i)).trans
          ((hD₃ z).trans (mul_le_mul_of_nonneg_left (hQhi z) (by positivity)))
      exact add_le_add (mul_le_mul_of_nonneg_left hE2 hL) hE3
  have hDiv (i : ι) : Integrable (fun z => (divergence W (A i) z)^2) p := by
    have hd (j : ι) : MemLp (fun z => partialD j W z * A i j z) 2 p := by
      have hc : Continuous (fun z => partialD j W z * A i j z) :=
        (hWl j).continuous.mul (hA i j).continuous
      refine ((hS j).norm.const_mul B).mono' hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [norm_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hA0 i j z) (norm_nonneg _)
    have he (j : ι) : MemLp (partialD j (A i j)) 2 p :=
      (memLp_const B).mono' ((partial_contDiff (k:=1) (hA i j) j).continuous.aestronglyMeasurable)
        (ae_of_all _ fun z => hA1 i j j z)
    have hm : MemLp (divergence W (A i)) 2 p :=
      memLp_finsetSum univ (fun j _ => (hd j).sub (he j))
    have hh := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    simpa only [Real.norm_eq_abs,sq_abs] using hh
  rw [hν]
  refine ⟨hDiv,?_⟩
  change (∑ i, ∫ z, (divergence W (A i) z)^2 ∂p) ≤ _ * ∫ z, Q z ∂p
  calc
    _ ≤ ∑ i, ∫ z, E i z ∂p := sum_le_sum fun i _ =>
      weighted_row_curvature_bochner W hW hZ (A i) (hA i) hS hB hL (hA0 i) (hA1 i) hW2
        (fun z => tiltPotential_hessian_upper hP2 hHP x z c (fun j => A i j z))
    _ = ∫ z, ∑ i, E i z ∂p := (integral_finsetSum univ fun i _ => hE i).symm
    _ ≤ ∫ z, (L*(c^2*S₂)+c^4*S₃)*Q z ∂p := by
      apply integral_mono (integrable_finsetSum univ fun i _ => hE i) (hQI.const_mul _)
      intro z
      have hEtotal : (∑ i, E i z) = L*D₂ z + D₃ z := by
        simp only [E,D₂,D₃,sum_add_distrib,mul_sum]
      change (∑ i, E i z) ≤ (L*(c^2*S₂)+c^4*S₃)*Q z
      rw [hEtotal]
      calc
        _ ≤ L*((c^2*S₂)*Q z)+(c^4*S₃)*Q z :=
          add_le_add (mul_le_mul_of_nonneg_left (hD₂ z) hL) (hD₃ z)
        _ = _ := by ring
    _ = _ := integral_const_mul _ _

end
end ColdStartV13.GainHeatWeightedEnergy
