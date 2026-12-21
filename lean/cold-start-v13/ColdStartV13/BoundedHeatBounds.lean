import ColdStartV13.StandardAxiomAudit
import ColdStartV13.BoundedHeatPDE
import ColdStartV13.GainFlowJoint

/-! Uniform spatial jets of the bounded heat test on positive windows,
and a genuine chain rule along arbitrary differentiable paths. -/
namespace ColdStartV13.BoundedHeatBounds
open Set Filter Topology MeasureTheory InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.BoundedBackwardHeat ColdStartV13.BoundedHeatKernel
open ColdStartV13.BoundedHeatPDE ColdStartV13.GainFlowJoint
open scoped Laplacian BoundedContinuousFunction
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem D_translate (u : ℝ) (y x : E) :
    D u y x = D u 0 (x-y) := by simp [D,K,weight]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem DD_translate (u : ℝ) (y x : E) :
    DD u y x = DD u 0 (x-y) := by simp [DD,D,K,weight]

/-- Both spatial derivatives and the time-PDE rate are bounded uniformly in
space on every compact positive variance interval. -/
theorem bounded_heat_jet_window (f : E →ᵇ ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc a b, ∀ y,
      ‖fderiv ℝ (applyHeat f u) y‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (applyHeat f u)) y‖ ≤ C ∧
      ‖(Δ (applyHeat f u)) y‖ ≤ (Module.finrank ℝ E:ℝ)*C := by
  obtain ⟨B,hB,hAt⟩ := kernel_spatial_envelope ha hab (0:E)
  have hB0 (x : E) : 0 ≤ B x := (norm_nonneg _).trans
    (hAt a ⟨le_rfl,hab⟩ 0 (Metric.mem_ball_self zero_lt_one) x).1
  let C := ‖f‖*∫ x, B x
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (integral_nonneg hB0)
  refine ⟨C,hC,fun u hu y => ?_⟩
  have hp := ha.trans_le hu.1
  have hS : Integrable (fun x => ‖f‖ * B (x-y)) volume :=
    ((hB.comp_sub_right y).const_mul ‖f‖)
  have hI (x : E) : ‖f x • D u y x‖ ≤ ‖f‖ * B (x-y) :=
    (norm_smul (f x) _).le.trans (mul_le_mul (f.norm_coe_le_norm x)
      ((D_translate u y x).symm ▸ (hAt u hu 0 (Metric.mem_ball_self zero_lt_one) (x-y)).2.1)
      (norm_nonneg _) (norm_nonneg _))
  have hJ (x : E) : ‖f x • DD u y x‖ ≤ ‖f‖ * B (x-y) :=
    (norm_smul (f x) _).le.trans (mul_le_mul (f.norm_coe_le_norm x)
      ((DD_translate u y x).symm ▸ (hAt u hu 0 (Metric.mem_ball_self zero_lt_one) (x-y)).2.2)
      (norm_nonneg _) (norm_nonneg _))
  have hIeq : (∫ x, ‖f‖ * B (x-y)) = C := by
    rw [integral_const_mul,integral_sub_right_eq_self]
  have hD : ‖heatD f u y‖ ≤ C := by
    let F := fun x => f x • D u y x
    have hDc : Continuous (fun x => D u y x) := by
      unfold D K weight
      fun_prop
    have hM : AEStronglyMeasurable F volume := (f.continuous.smul hDc).aestronglyMeasurable
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono (hS.mono' hM (Filter.Eventually.of_forall hI)).norm hS hI).trans_eq hIeq)
  have hDD : ‖heatDD f u y‖ ≤ C := by
    let F := fun x => f x • DD u y x
    -- The differentiating-under-integral domain gives the same Bochner
    -- integrability; use the explicit spatial continuity of the kernel jet.
    have hM : AEStronglyMeasurable F volume := by
      apply Continuous.aestronglyMeasurable
      apply f.continuous.smul
      unfold DD
      have hK : Continuous (fun x => K u y x) := by unfold K weight; fun_prop
      have hD' : Continuous (fun x => D u y x) := by unfold D K weight; fun_prop
      exact ((hK.div_const u).smul continuous_const).add
        (((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).continuous.comp
          (hD'.const_smul u⁻¹)).clm_apply
          ((I (E:=E)).continuous.comp (continuous_id.sub continuous_const)))
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono (hS.mono' hM (Filter.Eventually.of_forall hJ)).norm hS hJ).trans_eq hIeq)
  have he : fderiv ℝ (applyHeat f u) = heatD f u :=
    funext fun x => (applyHeat_hasFDerivAt f hp x).fderiv
  rw [he,(heatD_hasFDerivAt f hp y).fderiv]
  refine ⟨hD,hDD,?_⟩
  let c := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ c]
  refine (norm_sum_le _ _).trans ?_
  have hv (i : Fin (Module.finrank ℝ E)) :
      ‖iteratedFDeriv ℝ 2 (applyHeat f u) y ![c i,c i]‖ ≤ C := by
    rw [iteratedFDeriv_two_apply,he,(heatD_hasFDerivAt f hp y).fderiv]
    calc
      _ ≤ ‖heatDD f u y (c i)‖*‖c i‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖heatDD f u y‖ := by rw [c.norm_eq_one, mul_one]; simpa only [c.norm_eq_one,mul_one] using
        (heatDD f u y).le_opNorm (c i)
      _ ≤ C := hDD
  simpa [Finset.sum_const] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hv i)

/-- Differentiate the actual bounded backward-heat test along a genuine
path; both time and spatial contributions are identified. -/
theorem bounded_backward_heat_along (f : E →ᵇ ℝ) {b s : ℝ} (hs : s < b)
    (Y : ℝ → E) (v : E) (hY : HasDerivAt Y v s) :
    HasDerivAt (fun t => applyHeat f (b-t) (Y t))
      (-(Δ (applyHeat f (b-s))) (Y s)/2 + fderiv ℝ (applyHeat f (b-s)) (Y s) v) s := by
  let t := b-s
  have ht : 0 < t := sub_pos.mpr hs
  let G := fun q : ℝ×E => applyHeat f q.1 q.2
  let D := fun q : ℝ×E => fderiv ℝ (applyHeat f q.1) q.2
  have hD (u : ℝ) (hu : u ∈ Ioi (0:ℝ)) (x : E) : HasFDerivAt (applyHeat f u) (D (u,x)) x :=
    (applyHeat_spatial_contDiff f hu).differentiable (by norm_num) x |>.hasFDerivAt
  have H := joint_hasFDerivAt_of_time_space isOpen_Ioi (applyHeat f) D hD ht (Y s) _
    (applyHeat_PDE f ht (Y s)) (applyHeat_spatial_derivative_continuousAt f (t,Y s) ht)
  have h := H.comp_hasDerivAt s (((hasDerivAt_id s).const_sub b).prodMk hY)
  convert h using 1
  · rfl
  · change -(Δ (applyHeat f (b-s))) (Y s)/2 + fderiv ℝ (applyHeat f (b-s)) (Y s) v =
      (-1)*((Δ (applyHeat f (b-s))) (Y s)/2) + fderiv ℝ (applyHeat f (b-s)) (Y s) v
    ring

end
end ColdStartV13.BoundedHeatBounds

#assert_standard_axioms ColdStartV13.BoundedHeatBounds.bounded_heat_jet_window
#print axioms ColdStartV13.BoundedHeatBounds.bounded_heat_jet_window
#assert_standard_axioms ColdStartV13.BoundedHeatBounds.bounded_backward_heat_along
#print axioms ColdStartV13.BoundedHeatBounds.bounded_backward_heat_along
