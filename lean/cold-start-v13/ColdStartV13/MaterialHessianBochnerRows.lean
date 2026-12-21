import ColdStartV13.GainHeatSpatialEnergy
import ColdStartV13.GainHeatTilt

/-! Exact squared spatial row inputs for applying one more weighted
Bochner step to the actual material Hessian. The radial prefactors
are kept explicit, and all free Gaussian rows are summed before the
estimate. -/
namespace ColdStartV13.MaterialHessianBochnerRows

open Set InnerProductSpace Finset
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GaussianConvolution
open ColdStartV13.RelativeDeBruijn ColdStartV13.FisherSpatialCalculus
open ColdStartV13.GainHeatHessian ColdStartV13.GainHeatSpatialEnergy
open ColdStartV13.GainForceOutputHS ColdStartV13.GainHeatCoordinateJets
open ColdStartV13.HeatMomentJoint (smoothed_potential_joint_contDiffOn positiveVariance)
open ColdStartV13.CumulantMajorant (energy energy_nonneg)
open ColdStartV13.V13PosteriorForce (observationHessian)
open private sqrt_energy_ge from ColdStartV13.GainHeatSpatialEnergy
open private directional_affine from ColdStartV13.GainHeatTilt
open scoped NNReal ContDiff Topology BigOperators
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι

omit [DecidableEq ι] in
private theorem directional₄_eq_jet {f : W→ℝ} (hf : ContDiff ℝ 4 f) (y u v w z : W) :
    directional (directional (directional (directional f u) v) w) z y =
      iteratedFDeriv ℝ 4 f y (Fin.cons z (Fin.cons w (Fin.cons v (fun _ : Fin 1=>u)))) := by
  have hd := ((hf.iteratedFDeriv_right (i:=3) (m:=1) (by norm_num)).differentiable_one y)
  have h3 := hf.of_le (show (3:WithTop ℕ∞)≤4 by norm_num)
  rw [hd.iteratedFDeriv_succ_apply_left']
  simp only [Fin.cons_zero,Fin.tail_cons,← directional₃_eq_jet h3]
  rfl

set_option maxHeartbeats 820000 in
theorem actual_material_adjoint_spatial_rows {U : W→ℝ} {κ a r t : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1) (ht : 0<t) (ht1 : t<1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (x w z : W) :
    let F := scaledPotential U a
    let μ := gibbs F
    let ρ := r*Real.sqrt (1-t^2)
    let c := r*t
    let y := fun q : W=>x+c • q
    let P := smoothedPotential μ ρ
    let H := fun i=>hessEntry P w (basisDir i)
    let B := fun i j q=>r*directional (H i) (basisDir j) (y q)
    let Q := observationHessian F ρ (y z) w
    (∑ i,∑ j,∑ k,(partialD k (B i j) z)^2)≤(r^2*c^2*(2304*a/ρ^4))*Q ∧
    (∑ l,∑ k,∑ j,∑ i,(partialD l (partialD k (B i j)) z)^2)≤
      (r^2*c^4*(147456*a/ρ^6))*Q := by
  intro F μ ρ c y P H B Q
  have hρ : 0<ρ := mul_pos hr (Real.sqrt_pos.mpr (by
    nlinarith [mul_pos (sub_pos.mpr ht1) (show 0<1+t by linarith)]))
  have hρ1 : ρ≤1 := (mul_le_of_le_one_right hr.le (Real.sqrt_le_one.mpr (by nlinarith))).trans hr1
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  have hd := hU.differentiable one_ne_zero
  obtain ⟨hPr,hHP,_⟩ := ColdStartV13.SmoothGibbsCurvature.v13_normalized_posterior_curvature
    hk ha hρ hρ1 hsc hd hLip x₀ hmode
  let _ : MeasureTheory.IsProbabilityMeasure μ := hPr
  have hP : ContDiff ℝ 5 P := by
    have hJ := smoothed_potential_joint_contDiffOn μ 5
    have hCv : ContDiff ℝ 5 (fun z : W=>(ρ,z)) := contDiff_const.prodMk contDiff_id
    have hMap : MapsTo (fun z : W=>(ρ,z)) Set.univ (positiveVariance W) := fun _ _=>hρ
    exact contDiffOn_univ.mp (hJ.comp hCv.contDiffOn hMap)
  let φ := directional P w
  let f := meanForce μ F ρ
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hScale : ContDiff ℝ 1 (fun q : W=>Real.sqrt a • q) := by fun_prop
  have hF : ContDiff ℝ 1 F := hU.comp hScale
  have hGL : LipschitzWith a₀ (gradient F) :=
    ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient hd hLip a₀
  have hφ : φ=fun q=>inner ℝ w (f q) := by
    funext q
    rw [show f q=gradient P q from meanForce_eq_gradient_smoothed hF hGL hZ hρ q,
      real_inner_comm,inner_gradient_left]
    rfl
  have hφ4 : ContDiff ℝ 4 φ := directional_contDiff (n:=4) (by convert hP using 1; norm_num) w
  have hH (i : ι) : ContDiff ℝ 3 (H i) :=
    directional_contDiff (n:=3) (by convert hφ4 using 1; norm_num) (basisDir i)
  let T := fun i j=>directional (H i) (basisDir j)
  let D := fun i j k=>directional (T i j) (basisDir k)
  have hT (i j : ι) : ContDiff ℝ 2 (T i j) :=
    directional_contDiff (n:=2) (by convert hH i using 1; norm_num) (basisDir j)
  have hD (i j k : ι) : ContDiff ℝ 1 (D i j k) :=
    directional_contDiff (n:=1) (by convert hT i j using 1; norm_num) (basisDir k)
  have hY : Differentiable ℝ y := by unfold y; fun_prop
  have hB1 (i j k : ι) : partialD k (B i j)=fun q=>(r*c)*D i j k (y q) := by
    funext q
    change directional (fun p=>r*T i j (y p)) (basisDir k) q=_
    have hc : Differentiable ℝ (fun p=>T i j (y p)) :=
      ((hT i j).differentiable (by norm_num)).comp hY
    rw [directional_const_mul hc r (basisDir k)]
    change r*directional (fun p=>T i j (x+c • p)) (basisDir k) q=_
    rw [directional_affine _ ((hT i j).differentiable (by norm_num))]
    change r*(c*D i j k (y q))=_
    ring
  have hB2 (i j k l : ι) : partialD l (partialD k (B i j)) z =
      (r*c^2)*directional (D i j k) (basisDir l) (y z) := by
    rw [hB1]
    change directional (fun p=>(r*c)*D i j k (y p)) (basisDir l) z=_
    have hc : Differentiable ℝ (fun p=>D i j k (y p)) := (hD i j k).differentiable_one.comp hY
    rw [directional_const_mul hc (r*c) (basisDir l)]
    change (r*c)*directional (fun p=>D i j k (x+c • p)) (basisDir l) z=_
    rw [directional_affine _ (hD i j k).differentiable_one]
    change (r*c)*(c*directional (D i j k) (basisDir l) (y z))=_
    ring
  have h3 := (v13_tested_hessian_spatial_energies hk ha hρ hρ1 hU hsc hLip x₀ hmode (y z) w).2
  change (∑ i,∑ j,∑ k,(D i j k (y z))^2)≤(2304*a/ρ^4)*Q at h3
  let C := fun d : Fin 4→ι=>iteratedFDeriv ℝ 4 φ (y z) (fun i=>basisDir (d i))
  have hQ : 0≤Q := (show 0≤a/(κ+a)*‖w‖^2 by positivity).trans (hHP (y z) w).1
  have hBound : energy C≤((((2:ℝ)^4*(Nat.factorial 4:ℝ)*a*ρ/ρ^4)^2)/a)*Q := by
    have hh := v13_actual_tested_force_iterated_hs hk ha hρ hU hsc hLip x₀ hmode (y z) w 4 (by decide)
    change Real.sqrt a*Real.sqrt (energy (fun d : Fin 4→ι=>iteratedFDeriv ℝ 4
      (fun q=>inner ℝ w (f q)) (y z) (fun i=>basisDir (d i))))≤_ at hh
    rw [← hφ] at hh
    exact sqrt_energy_ge ha (by positivity) (energy_nonneg _) hQ hh
  have hE : (∑ l,∑ k,∑ j,∑ i,(directional (D i j k) (basisDir l) (y z))^2)=energy C := by
    rw [energy_cons 3]
    simp_rw [energy_cons 2,energy_cons 1,energy_one]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    congr 1
    change directional (directional (directional (directional φ (basisDir i)) (basisDir j))
      (basisDir k)) (basisDir l) (y z)=_
    rw [directional₄_eq_jet hφ4]
    unfold C
    congr 1
    funext q
    fin_cases q <;> rfl
  have h4 : energy C≤(147456*a/ρ^6)*Q := by
    refine hBound.trans_eq ?_
    congr 1
    norm_num [Nat.factorial]
    field_simp [ha.ne',hρ.ne']
    ring
  constructor
  · simp_rw [hB1,mul_pow,← mul_sum]
    calc
      _ ≤ (r^2*c^2)*((2304*a/ρ^4)*Q) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  · have hc : (c^2)^2=c^4 := by ring
    simp_rw [hB2,mul_pow,hc,← mul_sum]
    rw [hE]
    calc
      _ ≤ (r^2*c^4)*((147456*a/ρ^6)*Q) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring

end
end ColdStartV13.MaterialHessianBochnerRows

#print axioms ColdStartV13.MaterialHessianBochnerRows.actual_material_adjoint_spatial_rows
