import ColdStartV13.ClockTableHessian
import ColdStartV13.ClockInverseCaps
import ColdStartV13.ClockKinematicMoments
import ColdStartV13.LocalZeroGainExpectation

/-! Physical fixed-clock integrability pays all four raw Jacobian terms
under any genuine exp-square fibre law. The derivative growth is
proved from the original force oracle and the actual implicit table. -/
namespace ColdStartV13.PhysicalClockMoments
open MeasureTheory Filter Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockC11 ColdStartV13.ClockTableHessian ColdStartV13.ClockInverseCaps
open ColdStartV13.ClockKinematicMoments ColdStartV13.ExponentialSquareMoment
open ColdStartV13.ComparisonTableTree ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag
open ColdStartV13.LocalZeroGainClock ColdStartV13.LocalZeroGainVelocityBounds ColdStartV13.LocalZeroGainExpectation
open ColdStartV13.ClockCorrectedPair ColdStartV13.ClockDefectDerivative ColdStartV13.ClockWeightedPair
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ContDiff NNReal
noncomputable section
variable {i : Type} [Fintype i] [DecidableEq i]
variable {p : ℕ} {q L r : ℝ}

set_option maxHeartbeats 1300000 in
omit [DecidableEq i] in
theorem actual_physical_clock_kinematic_moments {U : V i→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hU : ContDiff ℝ 1 U)
    (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V i) (hmode : ∀ x,U x₀≤U x)
    (F : Frame p q L (V i)) (hForce : ∀ t,F.force t = meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) t)
    (hr : 0<r) (hr1 : r≤1) (x : V i) (u : ℝ) (hu : u∈Icc (0:ℝ) 1)
    {k : NNReal} (hCorr : LipschitzWith k (correction F hr hr1 u)) (hk' : k<1)
    (μ : Measure (V i×V i)) (hμ : HasMoment μ) :
    let T := fun y : ℝ×(V i×V i) => phi0 F hr hr1 y.1 (x,y.2)
    let Φ := fun z => T (u,z)
    let v := fun z => velocity T (u,z)
    let M := inverseFibre Φ
    MemLp (pull M v) 2 μ ∧
      Integrable (fun z => ‖fderiv ℝ (pull M v) z‖) μ ∧
      Integrable (traceVelocity M v) μ ∧
      Integrable (fun z => fderiv ℝ referencePotential (Φ z) (v z)) μ := by
  intro T Φ v M
  have hF₂ (t : ℝ) (ht : 0<t) (_ : t≤1) : ContDiff ℝ 2 (F.force t) := by
    rw [hForce]
    exact actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode t ht 2
  have hF₁ (t : ℝ) (ht : 0<t) (ht1 : t≤1) : ContDiff ℝ 1 (F.force t) := (hF₂ t ht ht1).of_le (by norm_num)
  have hT : ContDiff ℝ 2 T := phi0_clock_contDiff F hr hr1 hF₂ x
  have hΦ : ContDiff ℝ 2 Φ := hT.comp (contDiff_const.prodMk contDiff_id)
  have hv : Differentiable ℝ v := ((ContinuousLinearMap.apply ℝ (V i×V i) ((1,0):ℝ×(V i×V i))).contDiff.comp
    ((hT.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).comp
        (contDiff_const.prodMk contDiff_id))).differentiable one_ne_zero
  obtain ⟨_,⟨LΦ,hLΦ⟩,⟨KΦ,hKΦ⟩⟩ :=
    actual_physical_clock_phi_cap hk ha hU hsc hLip x₀ hmode F hForce hr hr1 x u
  obtain ⟨B,hB,hVel⟩ := velocity_uniform_bounds F hr hr1 x hF₂
  have hI (z : V i×V i) : IsUnit (fderiv ℝ Φ z) ∧ ‖M z‖≤(1-(k:ℝ))⁻¹ :=
    actual_clock_inverse_norm F hr hr1 hF₁ u hCorr hk' x z
  have hMd : Differentiable ℝ M := by
    intro z
    obtain ⟨w,hw⟩ := (hI z).1
    exact inverseFibre_differentiableAt hΦ.contDiffAt ⟨ContinuousLinearEquiv.ofUnit w,hw⟩
  let M₀ : NNReal := (1-k)⁻¹
  have hMN (z : V i×V i) : ‖M z‖≤M₀ := by
    simpa only [M₀,NNReal.coe_inv,NNReal.coe_sub hk'.le,NNReal.coe_one] using (hI z).2
  have hML : LipschitzWith (M₀^2*KΦ) M :=
    bounded_units_inverse_lipschitz hKΦ (fun z => (hI z).1) hMN
  let C := ‖Φ 0‖+(LΦ:ℝ)+B+(M₀:ℝ)+(M₀:ℝ)^2*(KΦ:ℝ)+2
  have hC : 0≤C := by unfold C; positivity
  have hpowC : 0≤(M₀:ℝ)^2*(KΦ:ℝ) := by positivity
  have hPhi (z : V i×V i) : ‖Φ z‖≤C*(1+‖z‖) := by
    have hz := hLΦ.norm_sub_le z 0
    rw [sub_zero] at hz
    have h1 := (norm_le_norm_sub_add (Φ z) (Φ 0)).trans (add_le_add hz le_rfl)
    have hLC : (LΦ:ℝ)≤C := by
      unfold C
      linarith only [norm_nonneg (Φ 0),hB,M₀.coe_nonneg,hpowC]
    have h0C : ‖Φ 0‖≤C := by
      unfold C
      linarith only [LΦ.coe_nonneg,hB,M₀.coe_nonneg,hpowC]
    exact h1.trans ((add_le_add (mul_le_mul_of_nonneg_right hLC (norm_nonneg _)) h0C).trans_eq (by ring))
  have hBC : B≤C := by
    unfold C
    linarith only [norm_nonneg (Φ 0), LΦ.coe_nonneg, hB, M₀.coe_nonneg,
      hpowC]
  have hMC : (M₀:ℝ)≤C := by
    unfold C
    linarith only [norm_nonneg (Φ 0), LΦ.coe_nonneg, hB, M₀.coe_nonneg,
      hpowC]
  have hKC : (M₀:ℝ)^2*(KΦ:ℝ)≤C := by
    unfold C
    linarith only [norm_nonneg (Φ 0), LΦ.coe_nonneg, hB, M₀.coe_nonneg,
      hpowC]
  have hCC : 2≤C := by
    unfold C
    linarith only [norm_nonneg (Φ 0), LΦ.coe_nonneg, hB, M₀.coe_nonneg,
      hpowC]
  refine first_clock_integrable μ hμ Φ v referencePotential M hΦ.continuous hv hMd hC hPhi
    (fun z=> ((hVel u hu z).1).trans (mul_le_mul_of_nonneg_right hBC (by positivity)))
    (fun z=> ((hVel u hu z).2).trans hBC) (fun z=> (hMN z).trans hMC) ?_ ?_
  · intro z
    have h := (hMd z).hasFDerivAt.le_of_lipschitz hML
    exact (by simpa only [NNReal.coe_mul,NNReal.coe_pow] using h : ‖fderiv ℝ M z‖≤(M₀:ℝ)^2*(KΦ:ℝ)).trans hKC
  · intro z
    rw [(refPotential_derivative z).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have h1 := gaussian_covector_bound z w
    exact h1.trans (mul_le_mul_of_nonneg_right (by
       calc _ ≤ C*‖z‖ := mul_le_mul_of_nonneg_right hCC (norm_nonneg _)
            _ ≤ C*(1+‖z‖) := by gcongr; linarith) (norm_nonneg _))

end
end ColdStartV13.PhysicalClockMoments
