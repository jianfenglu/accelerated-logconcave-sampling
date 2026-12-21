import ColdStartV13.ComparisonTableTree

/-!
# Fejér clock transfer on the exact initial controller table

A certified continuous comparison path is evaluated at the actual
padded controller nodes. The fitted-primitive error is precisely its
residual in the actual root fixed-point equation; no extra pointwise
samples, interpolation rule, or approximate solver is introduced.
-/
namespace ColdStartV13.InitialClockResidual
open Set
open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.QuadratureFit
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureFitTransfer ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree ColdStartV13.ImplicitRowMap
open scoped BigOperators

noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The source matrix contraction converts an error in the affine
equation to a displacement. Works also in a probability (L^2) space. -/
theorem row_residual_bound (A : ι → ι → ℝ) (f : ι → E → E) {a M : NNReal}
    (hf : ∀ j, LipschitzWith a (f j)) (hrow : ∀ i, ∑ j, |A i j| ≤ (M : ℝ))
    (hc : a*M < 1) (rhs Y : ι → E) :
    ‖solve A f hf hrow hc rhs-Y‖ ≤ ‖rhs-residual A f Y‖/(1-(a:ℝ)*(M:ℝ)) := by
  simpa only [solve_residual A f hf hrow hc Y] using
    (solve_dist_bound A f hf hrow hc rhs (residual A f Y))

def rootGridEquiv {p : ℕ} (hp : 1 ≤ p) : Clock p ≃ Grid (gridN p) :=
  finCongr (congrArg (·+1) (order_gridN p hp).symm)

theorem rootGridEquiv_node {p : ℕ} (hp : 1 ≤ p) (i : Clock p) :
    node (order (gridN p)) (rootGridEquiv hp i) = node ((2^p)^2) i := by
  simp [rootGridEquiv,order_gridN p hp]

theorem controller_rootCoeff_action {p : ℕ} (hp : 1 ≤ p) (f : ℝ → E) (v : ℝ) :
    ∑ i : Clock p, rootCoeff p v i • f (node ((2^p)^2) i) =
      -(v/4) • ∫ t in (0:ℝ)..v, fitFunction (gridN p) (2^p)
        (fun j => f (node (order (gridN p)) j)) t := by
  rw [← InitialRow.coeff_action]
  refine Finset.sum_equiv (rootGridEquiv hp) (fun _ => by simp) (fun i _ => ?_)
  rw [rootGridEquiv_node hp i,rootCoeff_exact hp]
  rfl

def idealRoot (X Z : E) (f : ℝ → E) (v : ℝ) : E :=
  X+(v/2) • Z-(v/4) • ∫ t in (0:ℝ)..v, f t

theorem root_residual_exact {p : ℕ} (hp : 1 ≤ p) (X Z : E) (f : ℝ → E)
    (force : Clock p → E → E)
    (hSamples : ∀ i : Clock p, f (node ((2^p)^2) i)=force i (idealRoot X Z f (node ((2^p)^2) i)))
    (i : Clock p) :
    let v := node ((2^p)^2) i
    let Y := fun j : Clock p => idealRoot X Z f (node ((2^p)^2) j)
    (residual (rootMatrix p) force Y i) - (X+(v/2) • Z) =
      -(v/4) • ((∫ t in (0:ℝ)..v, f t) -
        (∫ t in (0:ℝ)..v, fitFunction (gridN p) (2^p)
          (fun j => f (node (order (gridN p)) j)) t)) := by
  intro v Y
  have hSample (j : Clock p) : force j (Y j) = f (node ((2^p)^2) j) := (hSamples j).symm
  change (Y i-(∑ j, rootCoeff p v j • force j (Y j)))-(X+(v/2) • Z) = _
  simp only [hSample]
  rw [controller_rootCoeff_action hp]
  simp only [Y,idealRoot,smul_sub,neg_smul]
  abel

/-- Exact-controller initial comparison error from the actual continuous
ideal-force samples and the one-dimensional pure derivative certificate.
The argument is Banach-valued, so it also applies directly to Gaussian
conditional RMS once that certificate is available in (L^2). -/
theorem initial_clock_fit_bound {p k : ℕ} (hp : 1 ≤ p) (hFreq : 2*(k+4) ≤ 2^p)
    (X Z : E) {f : ℝ → E} {B : ℝ} (hB : 0 ≤ B) (cert : SliceCertificate k f B)
    (force : Clock p → E → E) {a M : NNReal}
    (hf : ∀ j, LipschitzWith a (force j))
    (hrow : ∀ i, ∑ j, |rootMatrix p i j| ≤ (M : ℝ))
    (hc : a*M < 1)
    (hSamples : ∀ i : Clock p, f (node ((2^p)^2) i)=force i (idealRoot X Z f (node ((2^p)^2) i))) :
    let rhs := fun i : Clock p => X+(node ((2^p)^2) i/2) • Z
    let Y := fun i : Clock p => idealRoot X Z f (node ((2^p)^2) i)
    ‖solve (rootMatrix p) force hf hrow hc rhs-Y‖ ≤
      ((1+8*((2^p:ℕ):ℝ)^2)*baseError (2^p) k B)/4/(1-(a:ℝ)*(M:ℝ)) := by
  intro rhs Y
  let T : ℝ := (1+8*((2^p:ℕ):ℝ)^2)*baseError (2^p) k B
  have hT : 0 ≤ T := mul_nonneg (by positivity) (by unfold baseError; positivity)
  have hNN : 0 < 1-(a:ℝ)*(M:ℝ) := sub_pos.mpr (by exact_mod_cast hc)
  refine (row_residual_bound (rootMatrix p) force hf hrow hc rhs Y).trans ?_
  apply div_le_div_of_nonneg_right _ hNN.le
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ T/4)).mpr
  intro i
  let v := node ((2^p)^2) i
  have hv := node_mem_unitInterval ((2^p)^2) i
  change ‖rhs i-residual (rootMatrix p) force Y i‖ ≤ T/4
  rw [norm_sub_rev,root_residual_exact hp X Z f force hSamples i]
  have hm : 2 ≤ 2^p := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hp
  have he := fit_primitive_error hm (order_gridN p hp) hFreq hB cert (t:=v) hv
  rw [norm_smul,Real.norm_of_nonpos (show -(v/4) ≤ 0 by linarith [hv.1]),neg_neg]
  have hv0 : 0 ≤ v := hv.1
  have hv1 : v ≤ 1 := hv.2
  have hv4 : 0 ≤ v/4 := div_nonneg hv0 (by norm_num)
  calc
    _ ≤ (v/4)*(v*T) := mul_le_mul_of_nonneg_left he hv4
    _ ≤ (1/4)*T := by
      have h₁ : v/4 ≤ 1/4 := by linarith
      have h₂ : v*T ≤ T := mul_le_of_le_one_left hT hv1
      exact mul_le_mul h₁ h₂ (mul_nonneg hv0 hT) (by norm_num)
    _ = T/4 := by ring

end
end ColdStartV13.InitialClockResidual
