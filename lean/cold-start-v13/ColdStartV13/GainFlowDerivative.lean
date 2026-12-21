import ColdStartV13.GainGlobal
import ColdStartV13.PosteriorHessianContinuity
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Differentiating the compact-time ODE endpoint map

Uniform spatial Taylor remainder along a compact reference trajectory,
then the linearized ODE and Grönwall. The result identifies the
Fréchet derivative with that linearized solution, not merely a
candidate tangent equation.
-/

open Set Metric Filter
open scoped NNReal Topology Uniformity

namespace ColdStartV13.GainFlowDerivative

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private local instance : NormedAddCommGroup (W →L[ℝ] W) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (W →L[ℝ] W) := ContinuousLinearMap.toNormedSpace

/-- Uniform Taylor remainder along the graph of a continuous compact
trajectory. Compactness is only needed for this graph, not the spatial
domain. -/
theorem uniform_spatial_taylor {a b : ℝ} (f : ℝ → W → W)
    (D : ℝ×W → W →L[ℝ] W)
    (hD : ∀ t ∈ Icc a b, ∀ z, HasFDerivAt (f t) (D (t,z)) z)
    (hDc : ∀ t ∈ Icc a b, ∀ z, ContinuousAt D (t,z))
    (α : ℝ → W) (hα : ContinuousOn α (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ t ∈ Icc a b, ∀ z, ‖z-α t‖ < δ →
      ‖f t z-f t (α t)-D (t,α t) (z-α t)‖ ≤ ε*‖z-α t‖ := by
  let C := (fun t : ℝ => (t,α t)) '' Icc a b
  have hC : IsCompact C := isCompact_Icc.image_of_continuousOn (continuous_id.continuousOn.prodMk hα)
  have hDc' (p : ℝ×W) (hp : p ∈ C) : ContinuousAt D p := by
    obtain ⟨t,ht,rfl⟩ := hp
    exact hDc t ht (α t)
  have hu := hC.uniformContinuousAt_of_continuousAt D hDc'
    (dist_mem_uniformity hε : {(u,v) : (W→L[ℝ] W)×(W→L[ℝ] W) | dist u v < ε} ∈ 𝓤 _)
  obtain ⟨δ,hδ,hmod⟩ := mem_uniformity_dist.mp hu
  refine ⟨δ,hδ,fun t ht z hz => ?_⟩
  let A := D (t,α t)
  let g := fun w => f t w-A w
  have hg (w : W) (hw : w ∈ ball (α t) δ) :
      HasFDerivWithinAt g (D (t,w)-A) (ball (α t) δ) w :=
    ((hD t ht w).sub A.hasFDerivAt).hasFDerivWithinAt
  have hb (w : W) (hw : w ∈ ball (α t) δ) : ‖D (t,w)-A‖ ≤ ε := by
    have hdist : dist (t,α t) (t,w) < δ := by
      rw [Prod.dist_eq,dist_self,dist_comm (α t) w,max_eq_right (dist_nonneg)]
      exact hw
    have h := hmod hdist (mem_image_of_mem _ ht)
    change dist (D (t,α t)) (D (t,w)) < ε at h
    rw [dist_comm,dist_eq_norm] at h
    exact h.le
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hg hb (convex_ball ..)
    (mem_ball_self hδ) (by exact (dist_eq_norm z (α t)).symm ▸ hz)
  change ‖f t z - A z - (f t (α t)-A (α t))‖ ≤ _ at h
  simpa only [map_sub,sub_sub_sub_comm] using h

variable [CompleteSpace W]

private theorem linearized_solution (A : ℝ → W →L[ℝ] W) {a b : ℝ} (hab : a < b)
    (K : ℝ≥0) (hA : ContinuousOn A (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K) :
    ∃ J : ℝ → W →L[ℝ] W, J a = ContinuousLinearMap.id ℝ W ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt J ((A t).comp (J t)) (Icc a b) t := by
  apply ColdStartV13.GainGlobal.ode_on_compact_right (fun t U => (A t).comp U) hab K 0
  · intro t ht
    apply LipschitzWith.of_dist_le_mul
    intro M N
    simp only [dist_eq_norm,← ContinuousLinearMap.comp_sub]
    exact ((A t).opNorm_comp_le (M-N)).trans (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _))
  · intro U
    exact hA.clm_comp continuousOn_const
  · intro t _
    simp

private theorem gronwall_zero_homogeneous {K m T : ℝ} :
    gronwallBound 0 K m T = m * gronwallBound 0 K 1 T := by
  by_cases h : K = 0
  · simp [h,gronwallBound_K0]
  · simp only [gronwallBound_of_K_ne_0 h]
    simp only [zero_mul,zero_add,div_eq_mul_inv]
    ring

/-- If the field is spatially C¹ with jointly continuous derivative and is
uniformly Lipschitz on a compact time interval, then its endpoint flow
is Fréchet differentiable in the initial point, with derivative equal
to the solution of the actual variational equation. -/
theorem endpoint_hasFDerivAt {a b : ℝ} (hab : a < b)
    (f : ℝ → W → W) (K : ℝ≥0)
    (hL : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (D : ℝ×W → W →L[ℝ] W)
    (hD : ∀ t ∈ Icc a b, ∀ z, HasFDerivAt (f t) (D (t,z)) z)
    (hDc : ∀ t ∈ Icc a b, ∀ z, ContinuousAt D (t,z))
    (α : W → ℝ → W) (hα₀ : ∀ x, α x a = x)
    (hα : ∀ x t, t ∈ Icc a b → HasDerivWithinAt (α x) (f t (α x t)) (Icc a b) t)
    (x : W) :
    ∃ J : ℝ → W→L[ℝ]W, J a = ContinuousLinearMap.id ℝ W ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt J ((D (t,α x t)).comp (J t)) (Icc a b) t) ∧
      HasFDerivAt (fun y => α y b) (J b) x := by
  let A := fun t => D (t,α x t)
  have hAc : ContinuousOn A (Icc a b) := by
    intro t ht
    let j : ℝ → ℝ×W := fun s => (s,α x s)
    have hj : ContinuousWithinAt j (Icc a b) t :=
      continuousWithinAt_id.prodMk (hα x t ht).continuousWithinAt
    have hd : ContinuousAt D (j t) := hDc t ht (α x t)
    exact hd.comp_continuousWithinAt hj
  have hAn (t : ℝ) (ht : t ∈ Icc a b) : ‖A t‖ ≤ K := by
    change ‖D (t,α x t)‖ ≤ _
    rw [← (hD t ht (α x t)).fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ (hL t ht)
  obtain ⟨J,hJa,hJ⟩ := linearized_solution A hab K hAc hAn
  refine ⟨J,hJa,hJ,?_⟩
  let T := b-a
  let M := Real.exp (K*T)
  let C := gronwallBound 0 K 1 T
  have hM : 0 < M := Real.exp_pos _
  have hC : 0 ≤ C := by
    have h := gronwallBound_mono (by norm_num : 0 ≤ (0:ℝ)) (by norm_num : 0 ≤ (1:ℝ))
      K.coe_nonneg (sub_nonneg.mpr hab.le)
    simpa only [gronwallBound_x0] using h
  have hαc : ContinuousOn (α x) (Icc a b) := fun t ht => (hα x t ht).continuousWithinAt
  have hst (u : W) (t : ℝ) (ht : t ∈ Icc a b) :
      ‖α (x+u) t-α x t‖ ≤ M*‖u‖ := by
    have hh := dist_le_of_trajectories_ODE_of_mem (s:=fun _ => Set.univ)
      (fun s hs => (hL s (Ico_subset_Icc_self hs)).lipschitzOnWith)
      (fun s hs => (hα (x+u) s hs).continuousWithinAt)
      (fun s hs => (hα (x+u) s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ => Set.mem_univ _) hαc
      (fun s hs => (hα x s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ => Set.mem_univ _) (δ:=‖u‖)
      (by simp only [hα₀,dist_eq_norm,add_sub_cancel_left,le_rfl]) t ht
    rw [dist_eq_norm] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) K.coe_nonneg))
      (norm_nonneg u)).trans_eq (mul_comm _ _))
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  let η := ε/(M*(C+1))
  have hη : 0 < η := div_pos hε (mul_pos hM (by linarith))
  obtain ⟨δ,hδ,hTaylor⟩ := uniform_spatial_taylor f D hD hDc (α x) hαc hη
  filter_upwards [ball_mem_nhds (0:W) (div_pos hδ hM)] with u hu
  have hun : ‖u‖ < δ/M := by simpa only [mem_ball,dist_eq_norm,sub_zero] using hu
  have hnear (t : ℝ) (ht : t ∈ Icc a b) : ‖α (x+u) t-α x t‖ < δ :=
    (hst u t ht).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hM).mp hun)
  let err := fun t => α (x+u) t-α x t-J t u
  let err' := fun t => f t (α (x+u) t)-f t (α x t)-A t (J t u)
  have hE (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt err (err' t) (Icc a b) t := by
    have hj := (ContinuousLinearMap.apply ℝ W u).hasFDerivAt.comp_hasDerivWithinAt t
      (hJ t ht)
    exact ((hα (x+u) t ht).sub (hα x t ht)).sub hj
  have hOb (t : ℝ) (ht : t ∈ Icc a b) : ‖err' t‖ ≤ (K:ℝ)*‖err t‖+η*M*‖u‖ := by
    have hR := hTaylor t ht (α (x+u) t) (hnear t ht)
    have he : err' t = A t (err t) +
        (f t (α (x+u) t)-f t (α x t)-A t (α (x+u) t-α x t)) := by
      dsimp [err',err]
      rw [map_sub]
      abel
    rw [he]
    exact ((norm_add_le _ _).trans (add_le_add
      (((A t).le_opNorm (err t)).trans (mul_le_mul_of_nonneg_right (hAn t ht) (norm_nonneg _)))
      (hR.trans (mul_le_mul_of_nonneg_left (hst u t ht) hη.le)))).trans_eq (by ring)
  have h0 : ‖err a‖ ≤ 0 := by simp [err,hα₀,hJa]
  have hB := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hE t ht).continuousWithinAt)
    (fun t ht => (hE t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    h0 (fun t ht => hOb t (Ico_subset_Icc_self ht)) b (right_mem_Icc.mpr hab.le)
  rw [gronwall_zero_homogeneous] at hB
  change ‖err b‖ ≤ ε * ‖u‖
  apply hB.trans
  change η*M*‖u‖*C ≤ ε*‖u‖
  have hηM : η*M = ε/(C+1) := by dsimp [η]; field_simp
  rw [hηM]
  calc
    _ = ε * ‖u‖ * (C/(C+1)) := by ring
    _ ≤ ε * ‖u‖ * 1 := mul_le_mul_of_nonneg_left
      ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
    _ = _ := by rw [mul_one]

section Actual

open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainGlobal
open ColdStartV13.GainFieldLipschitz ColdStartV13.GaussianConvolution
open ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge
open ColdStartV13.PosteriorHessianContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace

/-- The actual two-row endpoint flow has the first spatial variation:
its derivative is the variational linear ODE driven by the exact
posterior Hessian through the gain and center maps. This does not
differentiate the external center or identify the pushforward law. -/
theorem v13_gain_flow_hasFDerivAt {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (x : E)
    (G : ℝ → Gain) (hG : ContDiff ℝ 1 G) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hgain : ∀ t ∈ Icc t₀ t₁, G t ∈ disk) :
    let F := scaledPotential U a
    let μ := gibbs F
    let v := actualVelocity μ F r x G
    let D := fun t z => fieldJacobian μ x r (G t) (deriv G t) z
    ∃ M : ℝ≥0, ∃ Φ : (E×E) ≃ (E×E), ∃ α : (E×E) → ℝ → (E×E),
      LipschitzWith M Φ ∧ LipschitzWith M Φ.symm ∧
      (∀ y, α y t₀ = y ∧ α y t₁ = Φ y ∧
        ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (α y) (v t (α y t)) (Icc t₀ t₁) t) ∧
      ∀ y, ∃ J : ℝ → (E×E) →L[ℝ] (E×E),
        J t₀ = ContinuousLinearMap.id ℝ (E×E) ∧
        (∀ t ∈ Icc t₀ t₁, HasDerivWithinAt J ((D t (α y t)).comp (J t)) (Icc t₀ t₁) t) ∧
        HasFDerivAt Φ (J t₁) y := by
  intro F μ v D
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  have hFs : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hF : LipschitzWith a₀ (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip a₀
  have hDg : Continuous (deriv G) := by
    have hf := (contDiff_one_iff_fderiv.mp hG).2
    simpa only [fderiv_apply_one_eq_deriv] using hf.clm_apply (continuous_const (y := (1:ℝ)))
  have hne : (Icc t₀ t₁).Nonempty := ⟨t₀,left_mem_Icc.mpr ht.le⟩
  obtain ⟨td,_,hd⟩ := isCompact_Icc.exists_isMaxOn hne hDg.nnnorm.continuousOn
  let K : ℝ≥0 := 2*‖r‖₊^2*a₀*‖deriv G td‖₊
  have hL (t : ℝ) (ht' : t ∈ Icc t₀ t₁) : LipschitzWith K (v t) :=
    (v13_gainField_space_uniform hk ha hr hr1 hU hsc hLip x₀ hmode x (hgain t ht')
      (deriv G t)).weaken (mul_le_mul_of_nonneg_left (hd ht') zero_le)
  obtain ⟨M,Φ,hΦ,hΦi,hpaths⟩ := v13_gain_compact_flow hk ha hr hr1 hU hsc hLip x₀ hmode x G hG ht hgain
  choose α hα using hpaths
  refine ⟨M,Φ,α,hΦ,hΦi,hα,fun y => ?_⟩
  have hD (t : ℝ) (ht' : t ∈ Icc t₀ t₁) (z : E×E) : HasFDerivAt (v t) (D t z) z :=
    gainField_hasFDerivAt_space hFs hF hZ x hr G t (hgain t ht') z
  let c := fun p : ℝ×(E×E) => (G p.1,deriv G p.1,p.2)
  have hc : Continuous c :=
    (hG.continuous.comp continuous_fst).prodMk ((hDg.comp continuous_fst).prodMk continuous_snd)
  have hDc (t : ℝ) (ht' : t ∈ Icc t₀ t₁) (z : E×E) :
      ContinuousAt (fun p : ℝ×(E×E) => D p.1 p.2) (t,z) :=
    (fieldJacobian_continuousAt μ x hr (c (t,z)) (hgain t ht')).comp
      (show ContinuousAt c (t,z) from hc.continuousAt)
  obtain ⟨J,hJ₀,hJ,hJend⟩ := endpoint_hasFDerivAt ht v K hL
    (fun p => D p.1 p.2) hD hDc α (fun z => (hα z).1) (fun z t ht' => (hα z).2.2 t ht') y
  refine ⟨J,hJ₀,hJ,?_⟩
  exact hJend.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => (hα z).2.1.symm)

end Actual

end
end ColdStartV13.GainFlowDerivative
