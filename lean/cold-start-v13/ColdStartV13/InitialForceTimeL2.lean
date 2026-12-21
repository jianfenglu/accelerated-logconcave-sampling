import ColdStartV13.GainHeatTiltCoordinates
import ColdStartV13.GainHeatSpatialEnergy
import ColdStartV13.GainHeatObservationTails
import ColdStartV13.WeightedBochnerOperator
import ColdStartV13.InitialForceHeatAdjoint
import ColdStartV13.GainHeatScalarLaw
import ColdStartV13.GainHeatCoordinateJets
import ColdStartV13.GainForceOutputHS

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
open ColdStartV13.InitialForceHeatAdjoint ColdStartV13.GainHeatScalarLaw
open ColdStartV13.GainForceOutputHS ColdStartV13.GainHeatCoordinateJets
open ColdStartV13.GainAngleRead ColdStartV13.GainAngleFlow ColdStartV13.ForceMixing
open ColdStartV13.CurvatureBridge
open ColdStartV13.CumulantMajorant (energy energy_nonneg)
open private potential_contDiff partial_contDiff from ColdStartV13.GaussianSobolev
open private sqrt_energy_ge from ColdStartV13.GainHeatSpatialEnergy

namespace ColdStartV13.InitialForceTimeL2

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem single_square_le_sum (x : ι→ℝ) (i : ι) :
    (x i)^2 ≤ ∑ j, (x j)^2 := Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)

private theorem norm_le_one_add_square (x : ℝ) : ‖x‖ ≤ 1+x^2 := by
  rw [Real.norm_eq_abs,← sq_abs]
  nlinarith [sq_nonneg (|x| - 1)]

set_option maxHeartbeats 2400000 in
/-- In the exact tilted observation law, the untruncated weighted heat adjoint
of the actual tested force have a dimension-free square-energy bound.
The expectation of the physical positive Hessian price is kept explicit. -/
theorem v13_initial_force_adjoint_energy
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
    let H := directional P w
    let ν := (linearObservationJoint μ x r g s).fst
    MemLp (divergence W (tiltGrad H x c)) 2 ν ∧
    (∫ z, (divergence W (tiltGrad H x c) z)^2 ∂ν) ≤
      ((1+c^2*a)*(c^2*(4*a)) + c^4*(64*a/ρ^2)) *
        ∫ z, observationHessian F ρ (x+c • z) w ∂ν := by
  intro F μ ρ c P W H ν
  let L := 1+c^2*a
  let S₁ := 4*a
  let S₂ := 64*a/ρ^2
  let Q := fun z => observationHessian F ρ (x+c • z) w
  let A := tiltGrad H x c
  let p := gibbs W
  have hρ : 0 < ρ := mul_pos hr hs
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hS₁ : 0 ≤ S₁ := by dsimp [S₁]; positivity
  have hS₂ : 0 ≤ S₂ := by dsimp [S₂]; positivity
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
  have hH : ContDiff ℝ 3 H :=
    directional_contDiff (n:=3) (hP.of_le (by norm_num)) w
  have hA (i : ι) : ContDiff ℝ 2 (A i) := by
    have h : ContDiff ℝ 3 (fun z => H (x+c • z)) := hH.comp (hAff 3)
    have h' : ContDiff ℝ (2+1) (fun z => H (x+c • z)) := by convert h using 1; norm_num
    exact directional_contDiff (n:=2) h' (basisDir i)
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
    have hv : ContDiff ℝ 2 (hessEntry P w w) :=
      directional_contDiff (n:=2) (by convert hH using 1; norm_num) w
    exact hv.continuous.comp (hAff 0).continuous
  have hQI : Integrable Q p := Integrable.of_bound hQ.aestronglyMeasurable (a*‖w‖^2)
    (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hQlo z)]; exact hQhi z)
  have hScale : ContDiff ℝ 1 (fun z : V ι => Real.sqrt a • z) := by fun_prop
  have hF : ContDiff ℝ 1 F := hU.comp hScale
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  have hGL : LipschitzWith a₀ (gradient F) :=
    ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
  have hZF := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hForce : H = fun z => inner ℝ w (meanForce μ F ρ z) := by
    funext z
    rw [meanForce_eq_gradient_smoothed hF hGL hZF hρ z, real_inner_comm, inner_gradient_left]
    rfl
  let D₁ := fun z => ∑ i : ι, (A i z)^2
  let D₂ := fun z => ∑ i : ι, ∑ j : ι, (partialD j (A i) z)^2
  have hD₁ (z : V ι) : D₁ z ≤ (c^2*S₁)*Q z := by
    let y := x+c • z
    let T := fun k : Fin 1 → ι => iteratedFDeriv ℝ 1 H y (fun j => basisDir (k j))
    have h := v13_actual_tested_force_iterated_hs hk ha hρ hU hsc hLip x₀ hmode y w 1 (by decide)
    change Real.sqrt a * Real.sqrt (energy (fun k : Fin 1→ι =>
      iteratedFDeriv ℝ 1 (fun v => inner ℝ w (meanForce μ F ρ v)) y (fun j => basisDir (k j)))) ≤ _ at h
    rw [← hForce] at h
    have hb := sqrt_energy_ge ha (by positivity) (energy_nonneg T) (hQlo z) h
    have hT : energy T = ∑ i : ι, (directional H (basisDir i) y)^2 := by
      rw [energy_one]
      simp only [T, iteratedFDeriv_one_apply, directional]
    have he : ((2:ℝ)^1*(Nat.factorial 1:ℝ)*a*ρ/ρ^1)^2/a = S₁ := by
      norm_num [S₁]
      field_simp [hρ.ne',ha.ne']; ring
    change energy T ≤ _ * Q z at hb
    rw [hT,he] at hb
    have hE (i : ι) : A i z = c*directional H (basisDir i) y :=
      tiltGrad_affine (hH.differentiable (by norm_num)) x z c i
    unfold D₁
    simp_rw [hE,mul_pow,← mul_sum]
    exact (mul_le_mul_of_nonneg_left hb (sq_nonneg c)).trans_eq (by ring)
  have hD₂ (z : V ι) : D₂ z ≤ (c^4*S₂)*Q z := by
    have hb := (v13_tested_hessian_spatial_energies hk ha hρ hρ1 hU hsc hLip x₀ hmode
      (x+c • z) w).1
    change (∑ i : ι, ∑ j : ι, (directional (directional H (basisDir i)) (basisDir j)
      (x+c • z))^2) ≤ S₂*Q z at hb
    have hE (i j : ι) : partialD j (A i) z =
      c^2*directional (directional H (basisDir i)) (basisDir j) (x+c • z) :=
      tiltGrad_deriv_affine (hH.of_le (by norm_num)) x z c i j
    unfold D₂
    simp_rw [hE,mul_pow,← mul_sum]
    rw [show (c^2)^2 = c^4 by ring]
    exact (mul_le_mul_of_nonneg_left hb (show 0 ≤ c^4 by positivity)).trans_eq (by ring)
  let K₁ := (c^2*S₁)*(a*‖w‖^2)
  let K₂ := (c^4*S₂)*(a*‖w‖^2)
  let B := 1+K₁+K₂+L
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁,S₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂,S₂]; positivity
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hA₁ (i : ι) (z : V ι) : (A i z)^2 ≤ K₁ := calc
    _ ≤ D₁ z := single_square_le_sum (fun k => A k z) i
    _ ≤ K₁ := (hD₁ z).trans (mul_le_mul_of_nonneg_left (hQhi z) (by positivity))
  have hA₂ (i j : ι) (z : V ι) : (partialD j (A i) z)^2 ≤ K₂ := calc
    _ ≤ D₂ z := (single_square_le_sum (fun k => partialD k (A i) z) j).trans
      (Finset.single_le_sum (fun i _ => sum_nonneg fun j _ => sq_nonneg (partialD j (A i) z)) (mem_univ i))
    _ ≤ K₂ := (hD₂ z).trans (mul_le_mul_of_nonneg_left (hQhi z) (by positivity))
  have hA0 (i : ι) (z : V ι) : ‖A i z‖ ≤ B :=
    (norm_le_one_add_square _).trans (by dsimp [B]; linarith [hA₁ i z])
  have hA1 (i j : ι) (z : V ι) : ‖partialD j (A i) z‖ ≤ B :=
    (norm_le_one_add_square _).trans (by dsimp [B]; linarith [hA₂ i j z])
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
  let E := fun z => L*D₁ z+D₂ z
  have hE : Integrable E p := by
    have hD (i j : ι) : Continuous (partialD j (A i)) :=
      (partial_contDiff (k:=1) (hA i) j).continuous
    have hEc : Continuous E :=
      (continuous_const.mul (continuous_finsetSum univ fun i _ => (hA i).continuous.pow 2)).add
      (continuous_finsetSum univ fun i _ => continuous_finsetSum univ fun j _ => (hD i j).pow 2)
    apply Integrable.of_bound hEc.aestronglyMeasurable (L*K₁+K₂)
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (show 0 ≤ E z from by unfold E D₁ D₂; positivity)]
      have hE₁ : D₁ z ≤ K₁ := (hD₁ z).trans (mul_le_mul_of_nonneg_left (hQhi z) (by positivity))
      have hE₂ : D₂ z ≤ K₂ := (hD₂ z).trans (mul_le_mul_of_nonneg_left (hQhi z) (by positivity))
      exact add_le_add (mul_le_mul_of_nonneg_left hE₁ hL) hE₂
  have hDiv : MemLp (divergence W A) 2 p := by
    have hd (i : ι) : MemLp (fun z => partialD i W z * A i z) 2 p := by
      have hc : Continuous (fun z => partialD i W z * A i z) :=
        (hWl i).continuous.mul (hA i).continuous
      refine ((hS i).norm.const_mul B).mono' hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [norm_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hA0 i z) (norm_nonneg _)
    have he (i : ι) : MemLp (partialD i (A i)) 2 p :=
      (memLp_const B).mono' ((partial_contDiff (k:=1) (hA i) i).continuous.aestronglyMeasurable)
        (ae_of_all _ fun z => hA1 i i z)
    exact memLp_finsetSum univ (fun i _ => (hd i).sub (he i))
  rw [hν]
  refine ⟨hDiv,?_⟩
  change (∫ z, (divergence W A z)^2 ∂p) ≤ _ * ∫ z, Q z ∂p
  calc
    _ ≤ ∫ z, E z ∂p := weighted_row_curvature_bochner W hW hZ A hA hS hB hL hA0 hA1 hW2
      (fun z => tiltPotential_hessian_upper hP2 hHP x z c (fun j => A j z))
    _ ≤ ∫ z, (L*(c^2*S₁)+c^4*S₂)*Q z ∂p := by
      apply integral_mono hE (hQI.const_mul _)
      intro z
      change L*D₁ z+D₂ z ≤ (L*(c^2*S₁)+c^4*S₂)*Q z
      calc
        _ ≤ L*((c^2*S₁)*Q z)+(c^4*S₂)*Q z :=
          add_le_add (mul_le_mul_of_nonneg_left (hD₁ z) hL) (hD₂ z)
        _ = _ := by ring
    _ = _ := integral_const_mul _ _

private theorem pullback_first_time_energy
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {γ : Measure X} {ν : Measure Y} {A : X→Y} (hA : Measurable A)
    (hLaw : Measure.map A γ = ν)
    {D : X→ℝ} {J : Y→ℝ} {t r a b Q : ℝ} (ht : 0 < t)
    (hD : ∀ z, t*D z = J (A z))
    (hJ₂ : MemLp J 2 ν)
    (hJ : (∫ z, (J z)^2 ∂ν) ≤
      ((1+(r*t)^2*a)*((r*t)^2*(4*a)) + (r*t)^4*b)*Q) :
    MemLp D 2 γ ∧ (∫ z, (D z)^2 ∂γ) ≤
      ((1+(r*t)^2*a)*(r^2*(4*a)) + r^4*t^2*b)*Q := by
  have hDe (z : X) : D z = t⁻¹ * J (A z) := by
    rw [← hD z,← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]
  have hmapped : MemLp J 2 (Measure.map A γ) := hLaw.symm ▸ hJ₂
  have hcomp := hmapped.comp_of_map hA.aemeasurable
  have hI := integral_map hA.aemeasurable (hmapped.aestronglyMeasurable.pow 2)
  change (∫ z, (J z)^2 ∂Measure.map A γ) = ∫ z, (J (A z))^2 ∂γ at hI
  rw [hLaw] at hI
  refine ⟨?_,?_⟩
  · rw [funext hDe]
    exact hcomp.const_mul _
  · simp_rw [hDe,mul_pow]
    rw [integral_const_mul,← hI]
    refine (mul_le_mul_of_nonneg_left hJ (sq_nonneg t⁻¹)).trans_eq ?_
    rw [← mul_assoc]
    congr 1
    field_simp [ht.ne']

set_option maxHeartbeats 1000000 in
/-- Actual first tested-time derivative on the untruncated original scalar
Gaussian tape. The singular-looking inverse time cancels the affine
observation gain. No higher-order time estimate is asserted. -/
theorem v13_initial_force_tested_time_L2
    {U : V ι→ℝ} {κ a r t : ℝ} (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (ht : 0<t) (ht1 : t<1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (x u : V ι)
    (A : ℝ → V ι → V ι) (hAt : Measurable (A t))
    (hLaw : Measure.map (A t) (stdGaussian (V ι)) =
      (linearObservationJoint (gibbs (scaledPotential U a)) x r t (Real.sqrt (1-t^2))).fst)
    (hA : ∀ z, HasDerivAt (fun s => A s z)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (x+(r*t) • A t z)) t) :
    let F := scaledPotential U a
    let μ := gibbs F
    let γ := stdGaussian (V ι)
    let ρ := r*Real.sqrt (1-t^2)
    let D := fun z => deriv (fun s => inner ℝ (meanForce μ F (r*Real.sqrt (1-s^2))
      (x+(r*s) • A s z)) u) t
    let ν := (linearObservationJoint μ x r t (Real.sqrt (1-t^2))).fst
    MemLp D 2 γ ∧
      (∫ z, (D z)^2 ∂γ) ≤
        ((1+(r*t)^2*a)*(r^2*(4*a)) + r^4*t^2*(64*a/ρ^2)) *
          ∫ z, observationHessian F ρ (x+(r*t) • z) u ∂ν := by
  intro F μ γ ρ D ν
  let c := r*t
  let s := Real.sqrt (1-t^2)
  let P := smoothedPotential μ ρ
  let H := directional P u
  let W := tiltPotential P x c
  let J := divergence W (tiltGrad H x c)
  have hsArg : 0 < 1-t^2 := by
    nlinarith [mul_pos (show 0<1-t by linarith) (show 0<1+t by linarith)]
  have hss : s^2 = 1-t^2 := Real.sq_sqrt hsArg.le
  have hs : 0 < s := Real.sqrt_pos.mpr hsArg
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg t]
  have hρ1 : r*s ≤ 1 := (mul_le_mul_of_nonneg_left hs1 hr.le).trans (by simpa using hr1)
  have hvar : s^2+t^2=1 := by linarith
  have hJ := v13_initial_force_adjoint_energy hk ha hr hρ1 hs hvar hU hsc hLip x₀ hmode x u
  change MemLp J 2 ν ∧ (∫ z, (J z)^2 ∂ν) ≤
    ((1+c^2*a)*(c^2*(4*a)) + c^4*(64*a/ρ^2)) *
      ∫ z, observationHessian F ρ (x+c • z) u ∂ν at hJ
  change Measure.map (A t) γ = ν at hLaw
  have hD (z : V ι) : t*D z = J (A t z) :=
    actual_axis_tested_deriv_time_weighted hk ha hr ht.le ht1 hU hsc hLip
      x₀ hmode x u (fun s => A s z) (hA z)
  exact pullback_first_time_energy
    hAt hLaw ht hD hJ.1 hJ.2

set_option maxHeartbeats 1000000 in
/-- The same derivative estimate for the literal smooth ordered-gain witness.
The observation-map equality is derived, not a further premise. -/
theorem v13_initial_ordered_axis_tested_time_L2
    {U : V ι→ℝ} {κ a r t b e : ℝ} (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (ht : 0<t) (ht1 : t<1) (htb : t<b) (he : 0<e)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (x u : V ι)
    (A : ℝ→ℝ→V ι→V ι→V ι) (hA₀ : ∀ θ x z, A 0 θ x z = z)
    (hAC : ContDiffOn ℝ 1 (fun p : AngleState (V ι) => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(V ι×V ι)))))
    (hPos : ∀ q ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → 0 < 1-q^2-θ^2)
    (hDt : ∀ q ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → ∀ y z,
      HasDerivAt (fun v => A v θ y z)
        (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
          (r*Real.sqrt (1-q^2-θ^2)) (y+(r*q) • A q θ y z)) q) :
    let F := scaledPotential U a
    let μ := gibbs F
    let γ := stdGaussian (V ι)
    let ρ := r*Real.sqrt (1-t^2)
    let D := fun z => deriv (fun s => inner ℝ (meanForce μ F (r*Real.sqrt (1-s^2))
      (x+(r*s) • A s 0 x z)) u) t
    let ν := (linearObservationJoint μ x r t (Real.sqrt (1-t^2))).fst
    MemLp D 2 γ ∧
      (∫ z, (D z)^2 ∂γ) ≤
        ((1+(r*t)^2*a)*(r^2*(4*a)) + r^4*t^2*(64*a/ρ^2)) *
          ∫ z, observationHessian F ρ (x+(r*t) • z) u ∂ν := by
  have htI : t ∈ Ioo (-b) b := ⟨by linarith,htb⟩
  have hh : ContDiff ℝ 1 (fun z => A t 0 x z) := by
    have hEmb : ContDiff ℝ 1 (fun z : V ι => (t,(0:ℝ),x,z) : V ι→AngleState (V ι)) := by fun_prop
    have hM : MapsTo (fun z : V ι => (t,(0:ℝ),x,z) : V ι→AngleState (V ι)) univ
        (Ioo (-b) b ×ˢ (univ : Set (ℝ×(V ι×V ι)))) := fun _ _ => ⟨htI,mem_univ _⟩
    exact contDiffOn_univ.mp (hAC.comp hEmb.contDiffOn hM)
  have hLaw := v13_axis_observation_map hk ha hr hr1 hU hsc hLip x₀ hmode
    ht htb he x A hA₀ hAC hPos hDt t (show t∈Icc (0:ℝ) t from ⟨ht.le,le_rfl⟩)
  exact v13_initial_force_tested_time_L2 hk ha hr hr1 ht ht1 hU hsc hLip x₀ hmode x u
    (fun q z => A q 0 x z) hh.continuous.measurable hLaw fun z => by
      simpa only [abs_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero] using
        hDt t htI 0 (by simpa using he.le) x z

end
end ColdStartV13.InitialForceTimeL2
