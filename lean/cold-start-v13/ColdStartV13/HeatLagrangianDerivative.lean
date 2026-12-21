import ColdStartV13.StandardAxiomAudit
import ColdStartV13.BoundedHeatBounds
import ColdStartV13.HeatFlowPulledHJ

/-! Actual derivative of the pulled Hopf–Lax/backward-heat energy at
interior times. Only a uniform integrable speed majorant for the
characteristics is needed; no extra smoothness of the Hopf–Lax test
and no common null set for all times are assumed. -/
namespace ColdStartV13.HeatLagrangianDerivative
open Set Filter Topology MeasureTheory InnerProductSpace
open ColdStartV13.TransportFromLSI ColdStartV13.HopfLaxGeometry ColdStartV13.HeatFlowPulledHJ
open ColdStartV13.BoundedBackwardHeat ColdStartV13.BoundedHeatPDE ColdStartV13.BoundedHeatBounds
open scoped Laplacian NNReal BoundedContinuousFunction
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem exp_two_sub_bound {M x y : ℝ} (hx : x ∈ Icc (-M) M) (hy : y ∈ Icc (-M) M) :
    ‖Real.exp (2*x)-Real.exp (2*y)‖ ≤ (2*Real.exp (2*M))*‖x-y‖ := by
  refine (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => ((hasDerivAt_id' u).const_mul 2).exp.hasDerivWithinAt) (fun u hu => ?_) hy hx
  rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_one,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hu.2])) (by norm_num)).trans_eq (mul_comm _ _)

def lagrangianIntegrand (T : ℝ → E ≃ E) (φ h : E →ᵇ ℝ) (b s : ℝ) (x : E) : ℝ :=
  Real.exp (2*hopfLaxAt φ (b-s) x)*(applyHeat h (b-s) (T s x))^2

def lagrangianRate (T : ℝ → E ≃ E) (w : ℝ → E → E) (φ h : E →ᵇ ℝ)
    (b s : ℝ) (x : E) : ℝ :=
  let y := T s x
  let g := applyHeat h (b-s)
  let A := Real.exp (2*hopfLaxAt φ (b-s) x)
  A*(‖fderiv ℝ (hopfLaxAt φ (b-s)) x‖^2*g y^2 +
    2*g y*(-(Δ g) y/2+fderiv ℝ g y (w s y)))

/-- Exact derivative of the weighted Lagrangian integral using genuine
Hopf–Lax and Gaussian semigroup derivatives. The speed domination is a
concrete sufficient integrability condition, not a premise about the
desired derivative or dissipation. -/
theorem lagrangian_hasDerivAt (q : Measure E) [IsProbabilityMeasure q]
    (hq : q ≪ volume) (T : ℝ → E ≃ E) (w : ℝ → E → E) (φ h : E →ᵇ ℝ)
    {b s : ℝ} (hs : s ∈ Ioo 0 b)
    (hTco : ∀ u ∈ Ioo 0 b, Continuous (T u : E → E))
    (hwco : Continuous (w s))
    (hT : ∀ u ∈ Ioo 0 b, ∀ x, HasDerivAt (fun τ => T τ x) (w u (T u x)) u)
    (M : E → ℝ) (hM : Integrable M q) (hM0 : ∀ x, 0 ≤ M x)
    (hvel : ∀ u ∈ Ioo 0 b, ∀ x, ‖w u (T u x)‖ ≤ M x) :
    Integrable (lagrangianRate T w φ h b s) q ∧
      HasDerivAt (fun u => ∫ x, lagrangianIntegrand T φ h b u x ∂q)
        (∫ x, lagrangianRate T w φ h b s x ∂q) s := by
  let S := Icc (s/2) ((s+b)/2)
  have hS : S ∈ 𝓝 s := Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
  have hsub : S ⊆ Ioo 0 b := fun u hu => ⟨(half_pos hs.1).trans_le hu.1,
    hu.2.trans_lt (by linarith [hs.2])⟩
  have hsS : s ∈ S := mem_of_mem_nhds hS
  let a := (b-s)/2
  have ha : 0 < a := half_pos (sub_pos.mpr hs.2)
  have hab : a ≤ b := by dsimp [a]; linarith [hs.1,hs.2]
  have hr (u : ℝ) (hu : u ∈ S) : b-u ∈ Icc a b := by
    exact ⟨by dsimp [a]; linarith [hu.2],sub_le_self _ (hsub hu).1.le⟩
  obtain ⟨C,hC,hJet⟩ := bounded_heat_jet_window h ha hab
  obtain ⟨K,hK⟩ := hopfLax_time_lipschitz_interval φ (b:=b) ha
  let H := fun u x => applyHeat h (b-u) (T u x)
  let P := fun u x => hopfLaxAt φ (b-u) x
  let W := fun u x => Real.exp (2*P u x)
  let F := lagrangianIntegrand T φ h b
  let dim := (Module.finrank ℝ E : ℝ)
  have hdim : 0 ≤ dim := by dsimp [dim]; positivity
  have hPnorm (u : ℝ) (hu : u ∈ S) (x : E) : ‖P u x‖ ≤ ‖φ‖ :=
    abs_le.mpr (hopfLax_bounds φ (ha.trans_le (hr u hu).1) x)
  have hWnorm (u : ℝ) (hu : u ∈ S) (x : E) : ‖W u x‖ ≤ Real.exp (2*‖φ‖) := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    exact mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans (hPnorm u hu x)) (by norm_num)
  have hHnorm (u : ℝ) (x : E) : ‖H u x‖ ≤ ‖h‖ := norm_applyHeat_le h _ _
  have hPD (u v : ℝ) (hu : u ∈ S) (hv : v ∈ S) (x : E) :
      ‖P u x-P v x‖ ≤ (K:ℝ)*‖u-v‖ := by
    have hh := (hK x).dist_le_mul (b-u) (hr u hu) (b-v) (hr v hv)
    simpa only [dist_eq_norm,sub_sub_sub_cancel_left,norm_sub_rev v u] using hh
  have hWD (u v : ℝ) (hu : u ∈ S) (hv : v ∈ S) (x : E) :
      ‖W u x-W v x‖ ≤ (2*Real.exp (2*‖φ‖)*(K:ℝ))*‖u-v‖ := by
    have hh := exp_two_sub_bound (abs_le.mp (hPnorm u hu x)) (abs_le.mp (hPnorm v hv x))
    exact hh.trans ((mul_le_mul_of_nonneg_left (hPD u v hu hv x) (by positivity)).trans_eq (by ring))
  let G := fun u x =>
    -(Δ (applyHeat h (b-u))) (T u x)/2 +
      fderiv ℝ (applyHeat h (b-u)) (T u x) (w u (T u x))
  have hHD (u : ℝ) (hu : u ∈ S) (x : E) : HasDerivAt (fun t => H t x) (G u x) u :=
    bounded_backward_heat_along h (hsub hu).2 (fun τ => T τ x) _ (hT u (hsub hu) x)
  let A := fun x => dim*C/2+C*M x
  have hA0 (x : E) : 0 ≤ A x := by
    dsimp [A]
    exact add_nonneg (div_nonneg (mul_nonneg hdim hC) (by norm_num)) (mul_nonneg hC (hM0 x))
  have hGbound (u : ℝ) (hu : u ∈ S) (x : E) : ‖G u x‖ ≤ A x := by
    obtain ⟨h₁,_,h₃⟩ := hJet (b-u) (hr u hu) (T u x)
    unfold G A
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa only [norm_div,norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using
        div_le_div_of_nonneg_right h₃ (by norm_num : (0:ℝ) ≤ 2)
    · exact ((fderiv ℝ (applyHeat h (b-u)) (T u x)).le_opNorm _).trans
        (mul_le_mul h₁ (hvel u (hsub hu) x) (norm_nonneg _) hC)
  have hTdiff (u v : ℝ) (hu : u ∈ S) (hv : v ∈ S) (x : E) :
      ‖H u x-H v x‖ ≤ A x*‖u-v‖ :=
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hHD z hz x).hasDerivWithinAt) (fun z hz => hGbound z hz x) hv hu
  let B := fun x => (2*Real.exp (2*‖φ‖)*(K:ℝ))*‖h‖^2+
    Real.exp (2*‖φ‖)*(2*‖h‖)*A x
  have hAInt : Integrable A q := (integrable_const _).add (hM.const_mul C)
  have hBInt : Integrable B q := (integrable_const _).add (hAInt.const_mul _)
  have hB0 (x : E) : 0 ≤ B x := by
    dsimp [B]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (hA0 x))
  have hFL (x : E) : LipschitzOnWith (Real.nnabs (B x)) (fun u => F u x) S := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    rw [dist_eq_norm,dist_eq_norm,Real.coe_nnabs,abs_of_nonneg (hB0 x)]
    change ‖W u x*H u x^2-W v x*H v x^2‖ ≤ _
    rw [show W u x*H u x^2-W v x*H v x^2 =
      (W u x-W v x)*H u x^2+W v x*(H u x-H v x)*(H u x+H v x) by ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_pow]
    have hFirst := mul_le_mul (hWD u v hu hv x)
      (pow_le_pow_left₀ (norm_nonneg _) (hHnorm u x) 2)
      (sq_nonneg _) (by positivity :
        0 ≤ (2*Real.exp (2*‖φ‖)*(K:ℝ))*‖u-v‖)
    have hSecond := mul_le_mul (mul_le_mul (hWnorm v hv x) (hTdiff u v hu hv x)
      (norm_nonneg _) (Real.exp_pos _).le)
      ((norm_add_le _ _).trans (add_le_add (hHnorm u x) (hHnorm v x)))
      (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hA0 x) (norm_nonneg _)))
    refine (add_le_add hFirst hSecond).trans_eq ?_
    unfold B
    ring
  have hFI (u : ℝ) (hu : u ∈ S) : Integrable (F u) q := by
    obtain ⟨L,hL⟩ := hopfLax_spatial_lipschitz φ (ha.trans_le (hr u hu).1)
    have hHc : Continuous (H u) :=
      (applyHeat_spatial_contDiff h (ha.trans_le (hr u hu).1)).continuous.comp (hTco u (hsub hu))
    have hWc : Continuous (W u) := Real.continuous_exp.comp
      ((continuous_const (y:=(2:ℝ))).mul hL.continuous)
    have hc : Continuous (F u) := hWc.mul (hHc.pow 2)
    refine Integrable.of_bound hc.aestronglyMeasurable (Real.exp (2*‖φ‖)*‖h‖^2)
      (Filter.Eventually.of_forall fun x => ?_)
    change ‖W u x*H u x^2‖ ≤ _
    rw [norm_mul,norm_pow]
    exact mul_le_mul (hWnorm u hu x) (pow_le_pow_left₀ (norm_nonneg _) (hHnorm u x) 2)
      (sq_nonneg _) (Real.exp_pos _).le
  have hFm : ∀ᶠ u in 𝓝 s, AEStronglyMeasurable (F u) q :=
    Filter.mem_of_superset hS fun u hu => (hFI u hu).aestronglyMeasurable
  let f := applyHeat h (b-s)
  have hf : ContDiff ℝ 2 f := applyHeat_spatial_contDiff h (sub_pos.mpr hs.2)
  have hlap : Continuous (Δ f) := by
    let c := stdOrthonormalBasis ℝ E
    rw [show (Δ f) = fun x => ∑ i, iteratedFDeriv ℝ 2 f x ![c i,c i] by
      exact laplacian_eq_iteratedFDeriv_orthonormalBasis f c]
    exact continuous_finsetSum _ fun _ _ => Continuous.eval
      (hf.continuous_iteratedFDeriv (by norm_num)) continuous_const
  have hGc : Continuous (G s) :=
    ((hlap.neg.div_const 2).comp (hTco s hs)).add
      (((hf.fderiv_right (m:=0) (by norm_num)).continuous.comp (hTco s hs)).clm_apply
        (hwco.comp (hTco s hs)))
  obtain ⟨L,hL⟩ := hopfLax_spatial_lipschitz φ (sub_pos.mpr hs.2)
  have hDm : AEStronglyMeasurable (lagrangianRate T w φ h b s) q := by
    have hc : Measurable (W s) := (Real.continuous_exp.comp ((continuous_const (y:=(2:ℝ))).mul hL.continuous)).measurable
    have hh : Measurable (H s) := (hf.continuous.comp (hTco s hs)).measurable
    have hd := measurable_fderiv ℝ (P s)
    exact (hc.mul (((hd.norm.pow_const 2).mul (hh.pow_const 2)).add
      ((measurable_const.mul hh).mul hGc.measurable))).aestronglyMeasurable
  have hD : ∀ᵐ x ∂q, HasDerivAt (fun u => F u x) (lagrangianRate T w φ h b s x) s := by
    filter_upwards [hq.ae_le (hL.ae_differentiableAt (μ := volume))] with x hx
    have hQ := hasDerivAt_along_pullback φ T b hs.2 x hx
    have hQ' : HasDerivAt (fun u => P u x) (‖fderiv ℝ (P s) x‖^2/2) s := by
      simpa only [P,Equiv.symm_apply_apply] using hQ
    have hW' := (hQ'.const_mul 2).exp
    convert hW'.mul ((hHD s hsS x).pow 2) using 1
    · rfl
    · simp only [lagrangianRate,H,P,G,Pi.pow_apply]
      ring
  exact hasDerivAt_integral_of_dominated_loc_of_lip hS hFm (hFI s hsS)
    hDm (Filter.Eventually.of_forall hFL) hBInt hD

end
end ColdStartV13.HeatLagrangianDerivative

#assert_standard_axioms ColdStartV13.HeatLagrangianDerivative.lagrangian_hasDerivAt
#print axioms ColdStartV13.HeatLagrangianDerivative.lagrangian_hasDerivAt
