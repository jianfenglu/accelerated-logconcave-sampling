import ColdStartV13.InitialRow
import ColdStartV13.ImplicitRowMap

/-! Initial Fejér solve: insert the exact nodal forces and transfer the
one-dimensional derivative certificate through the literal signed rows. -/
namespace ColdStartV13.VisitInitialFitResidual

open Set MeasureTheory
open ColdStartV13.Quadrature ColdStartV13.QuadratureFitTransfer ColdStartV13.QuadratureError ColdStartV13.QuadratureFit
open ColdStartV13.QuadratureTensor ColdStartV13.ImplicitRowMap
open scoped NNReal BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def initialTime (n : ℕ) (i : Grid n) : ℝ := node (order n) i

def rootRow (n M : ℕ) (i j : Grid n) : ℝ :=
  InitialRow.coeff n M (initialTime n i) j

def rootRight {n : ℕ} (X Z : E) (i : Grid n) : E :=
  X + (initialTime n i/2) • Z

/-- The exact force path is normalized to [0,1]; the original clock is v/2. -/
def exactCenter (X Z : E) (F : ℝ → E) (v : ℝ) : E :=
  X + (v/2) • (Z-(1/2 : ℝ) • (∫ x in (0 : ℝ)..v, F x))

private theorem time_in_unit (n : ℕ) (i : Grid n) : initialTime n i ∈ unit := by
  unfold initialTime unit
  exact node_mem_unitInterval _ _

/-- The source row residual when plugging the genuine transport samples
into the executable Fejér table, with no solver error included yet. -/
theorem exact_samples_root_residual {n M k : ℕ}
    (hM : 2 ≤ M) (horder : order n = M^2) (hFreq : 2*(k+4) ≤ M)
    (X Z : E) {F : ℝ → E} {B : ℝ} (hB : 0 ≤ B) (cert : SliceCertificate k F B)
    (force : Grid n → E → E)
    (hnode : ∀ i, force i (exactCenter X Z F (initialTime n i)) = F (initialTime n i)) :
    ‖residual (rootRow n M) force (fun i => exactCenter X Z F (initialTime n i))-
      rootRight X Z‖ ≤ ((1+8*(M : ℝ)^2)*baseError M k B)/4 := by
  let η := (1+8*(M : ℝ)^2)*baseError M k B
  have hη : 0 ≤ η := by unfold η baseError; positivity
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ η/4 by positivity)).2
  intro i
  let v := initialTime n i
  have hv := time_in_unit n i
  have hF := fit_primitive_error hM horder hFreq hB cert hv
  change ‖(∫ x in (0 : ℝ)..v, F x) -
      ∫ x in (0 : ℝ)..v, fitFunction n M (fun j => F (initialTime n j)) x‖ ≤ v*η at hF
  change ‖exactCenter X Z F v -
    (∑ j, InitialRow.coeff n M v j • force j (exactCenter X Z F (initialTime n j)))-
      (X+(v/2) • Z)‖ ≤ η/4
  simp_rw [hnode]
  rw [InitialRow.coeff_action]
  have he : exactCenter X Z F v -
    (-(v/4) • (∫ x in (0:ℝ)..v, fitFunction n M (fun j => F (initialTime n j)) x))-
      (X+(v/2) • Z) =
    -(v/4) • ((∫ x in (0:ℝ)..v, F x)-
      (∫ x in (0:ℝ)..v, fitFunction n M (fun j => F (initialTime n j)) x)) := by
    unfold exactCenter
    rw [smul_sub,smul_sub,← mul_smul,show (v/2)*(1/2)=v/4 by ring,neg_smul,neg_smul]
    abel
  rw [he,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (show 0 ≤ v/4 by exact div_nonneg hv.1 (by norm_num))]
  have hh := mul_le_mul_of_nonneg_left hF (show 0 ≤ v/4 by exact div_nonneg hv.1 (by norm_num))
  have hv₂ := mul_le_mul hv.2 hv.2 hv.1 zero_le_one
  exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_right hv₂ hη])

/-- Output of the actual root solve compared to exact transport centers,
with maximum-over-rows norm (in particular E can be Gaussian L²). -/
theorem initial_solve_center_fit {n M k : ℕ}
    (hM : 2 ≤ M) (horder : order n = M^2) (hFreq : 2*(k+4) ≤ M)
    (X Z : E) {F : ℝ → E} {B : ℝ} (hB : 0 ≤ B) (cert : SliceCertificate k F B)
    (force : Grid n → E → E)
    (hnode : ∀ i, force i (exactCenter X Z F (initialTime n i)) = F (initialTime n i))
    {a L : NNReal} (hLip : ∀ j, LipschitzWith a (force j))
    (hrow : ∀ i, ∑ j, |rootRow n M i j| ≤ (L:ℝ)) (hsmall : a*L<1) :
    ‖solve (rootRow n M) force hLip hrow hsmall (rootRight X Z)-
      (fun i => exactCenter X Z F (initialTime n i))‖ ≤
      (((1+8*(M : ℝ)^2)*baseError M k B)/4)/(1-(a:ℝ)*(L:ℝ)) := by
  have hpos : 0 < 1-(a:ℝ)*(L:ℝ) := sub_pos.mpr (by exact_mod_cast hsmall)
  let V := fun i => exactCenter X Z F (initialTime n i)
  have hR := exact_samples_root_residual hM horder hFreq X Z hB cert force hnode
  have hh := solve_dist_bound (rootRow n M) force hLip hrow hsmall (rootRight X Z)
    (residual (rootRow n M) force V)
  rw [solve_residual,norm_sub_rev (rootRight X Z)] at hh
  exact hh.trans (div_le_div_of_nonneg_right hR hpos.le)

open private norm_le_of_dual dual_apply_abs_le from ColdStartV13.QuadratureFitTransfer

omit [CompleteSpace E] in
/-- Perturbing actual sample values controls both the polynomial value and
its first derivative, with the very same weighted fit, for Banach data. -/
theorem initial_polynomial_data_perturbation {n M : ℕ}
    (hM : 2 ≤ M) (horder : order n = M^2)
    (u v : Grid n → E) {H : ℝ} (hH : 0 ≤ H)
    (hUV : ∀ i, ‖u i-v i‖ ≤ H) {t : ℝ} (ht : t ∈ unit) :
    ‖fitFunction n M u t-fitFunction n M v t‖ ≤ 8*(M:ℝ)^2*H ∧
    ‖fitSlope n M u t-fitSlope n M v t‖ ≤ 32*(M:ℝ)^5*H := by
  let d := fun i => u i-v i
  have hF : fitFunction n M d t=fitFunction n M u t-fitFunction n M v t := by
    simp only [fitFunction,d,smul_sub,Finset.sum_sub_distrib]
  have hS : fitSlope n M d t=fitSlope n M u t-fitSlope n M v t := by
    simp only [fitSlope,d,smul_sub,Finset.sum_sub_distrib]
  have hk (l : E →L[ℝ] ℝ) (hl : ‖l‖ ≤ 1) :=
    scalar_fit_value_slope_norm (fun i => l (d i)) hM horder hH
      (fun i => (dual_apply_abs_le hl (d i)).trans (hUV i)) ht
  rw [← hF,← hS]
  refine ⟨norm_le_of_dual (fun l hl => ?_), norm_le_of_dual (fun l hl => ?_)⟩
  · rw [map_fitFunction hM horder]
    exact (hk l hl).1
  · rw [map_fitSlope hM horder]
    exact (hk l hl).2

/-- Full value/slope transfer through the actual initial solve. The
remaining analytic input is precisely the high-derivative certificate
on the exact transport's force in normalized time. -/
theorem initial_solve_fitted_value_slope {n M k : ℕ}
    (hM : 2 ≤ M) (horder : order n = M^2) (hFreq : 2*(k+4) ≤ M)
    (X Z : E) {F : ℝ → E} {B : ℝ} (hB : 0 ≤ B) (cert : SliceCertificate k F B)
    (force : Grid n → E → E)
    (hnode : ∀ i, force i (exactCenter X Z F (initialTime n i)) = F (initialTime n i))
    {a L : NNReal} (hLip : ∀ j, LipschitzWith a (force j))
    (hrow : ∀ i, ∑ j, |rootRow n M i j| ≤ (L:ℝ)) (hsmall : a*L<1)
    {t : ℝ} (ht : t ∈ unit) :
    let D := (a:ℝ)*((((1+8*(M : ℝ)^2)*baseError M k B)/4)/(1-(a:ℝ)*(L:ℝ)))
    let Y := solve (rootRow n M) force hLip hrow hsmall (rootRight X Z)
    let V := fun i => force i (Y i)
    ‖F t-fitFunction n M V t‖ ≤ (1+8*(M:ℝ)^2)*baseError M k B+8*(M:ℝ)^2*D ∧
    ‖cert.profiles 1 t-fitSlope n M V t‖ ≤ (2+32*(M:ℝ)^5)*baseError M k B+32*(M:ℝ)^5*D := by
  intro D Y V
  let Q := fun i => F (initialTime n i)
  have hPos : 0 < 1-(a:ℝ)*(L:ℝ) := sub_pos.mpr (by exact_mod_cast hsmall)
  have hD : 0 ≤ D := by
    unfold D baseError
    exact mul_nonneg a.coe_nonneg (div_nonneg (by positivity) hPos.le)
  have hCenter := initial_solve_center_fit hM horder hFreq X Z hB cert force hnode hLip hrow hsmall
  have hForce (i : Grid n) : ‖Q i-V i‖ ≤ D := by
    change ‖F (initialTime n i) - force i (Y i)‖ ≤ D
    rw [← hnode i, norm_sub_rev]
    refine ((hLip i).norm_sub_le _ _).trans ?_
    have hw := (norm_le_pi_norm (Y-(fun j => exactCenter X Z F (initialTime n j))) i).trans hCenter
    change (a:ℝ)*‖Y i-exactCenter X Z F (initialTime n i)‖ ≤ D
    unfold D
    exact mul_le_mul_of_nonneg_left hw a.coe_nonneg
  have hNear := initial_polynomial_data_perturbation hM horder Q V hD hForce ht
  have hExact := fit_rates_from_derivatives hM horder hFreq hB cert ht
  refine ⟨?_,?_⟩
  · have hTriangle := norm_add_le (F t-fitFunction n M Q t)
      (fitFunction n M Q t-fitFunction n M V t)
    rw [sub_add_sub_cancel] at hTriangle
    exact hTriangle.trans (add_le_add hExact.1 hNear.1)
  · have hTriangle := norm_add_le (cert.profiles 1 t-fitSlope n M Q t)
      (fitSlope n M Q t-fitSlope n M V t)
    rw [sub_add_sub_cancel] at hTriangle
    exact hTriangle.trans (add_le_add hExact.2 hNear.2)


end
end ColdStartV13.VisitInitialFitResidual
