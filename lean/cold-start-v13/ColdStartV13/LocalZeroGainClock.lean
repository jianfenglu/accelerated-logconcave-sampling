import ColdStartV13.LocalZeroGainLag
import ColdStartV13.ClockDefectDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Smooth dependence on the true local clock. The actual implicit
force table is held fixed as u runs; only its prescribed projection
coefficients depend on u. -/
open private ColdStartV13.VisitCoefficients.prim ColdStartV13.VisitCoefficients.ones from ColdStartV13.VisitCoefficients

namespace ColdStartV13.LocalZeroGainClock
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.ComparisonTableTree ColdStartV13.LocalZeroGainBlock
open ColdStartV13.LocalZeroGainRN ColdStartV13.LocalZeroGainLag ColdStartV13.ClockDefectDerivative
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients ColdStartV13.VisitController ColdStartV13.QuadratureTail
open scoped ContDiff NNReal Polynomial

noncomputable section

private theorem polynomial_smooth (P : ℝ[X]) (n : ℕ∞ω) :
    ContDiff ℝ n (fun u : ℝ => P.eval u) := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => simpa only [Polynomial.eval_add] using hf.add hg
  | monomial m c =>
      simp only [Polynomial.eval_monomial]
      exact contDiff_const.mul (contDiff_id.pow m)

private theorem mode_smooth (j : ℕ) : ContDiff ℝ 1 (mode j) := by
  unfold mode
  exact (polynomial_smooth _ _).comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

private theorem time_moment_smooth (j : ℕ) :
    ContDiff ℝ 2 (fun u => moments ColdStartV13.VisitCoefficients.ones u j) := by
  have hC := (mode_smooth j).continuous
  have he : (fun u => moments ColdStartV13.VisitCoefficients.ones u j) =
      fun u => ∫ y in (0:ℝ)..u, mode j y := by
    funext u
    simp [moments,ColdStartV13.VisitCoefficients.ones]
  rw [he]
  apply (contDiff_succ_iff_deriv (n:=1)).2
  refine ⟨intervalIntegral.differentiable_integral_of_continuous hC, by simp,
    ?_⟩
  have hd (u : ℝ) : deriv (fun u => ∫ y in (0:ℝ)..u, mode j y) u = mode j u :=
    (intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable _ _)
      hC.aestronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt).deriv
  rw [funext hd]
  exact mode_smooth j

private theorem prim_smooth (n : ℕ) (i : Index n) :
    ContDiff ℝ 2 (fun u => ColdStartV13.VisitCoefficients.prim n u i) := by
  unfold ColdStartV13.VisitCoefficients.prim integ readRow datumWeight
  exact ContDiff.sum fun j _ => (time_moment_smooth j).mul contDiff_const

private theorem value_smooth (n : ℕ) (i : Index n) : ContDiff ℝ 2 (fun u => value n u i) := by
  unfold value readRow datumWeight
  apply ContDiff.sum
  intro j _
  refine ContDiff.mul ?_ contDiff_const
  unfold mode
  exact (polynomial_smooth _ _).comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

private theorem zeroRowW_smooth (p : ℕ) (q L r : ℝ) (j : Cube p) :
    ContDiff ℝ 2 (fun u => zeroRowW p q L r u j) := by
  unfold zeroRowW
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  apply ContDiff.sub
  · apply ContDiff.mul contDiff_const
    apply ContDiff.sub _ contDiff_const
    unfold dRow tensor
    exact ((value_smooth _ _).mul contDiff_const).mul contDiff_const
  · apply ContDiff.mul contDiff_const
    unfold zdRow tensor
    exact ((prim_smooth _ _).mul contDiff_const).mul contDiff_const

private theorem zeroRowG_smooth (p : ℕ) (j : Cube p) :
    ContDiff ℝ 2 (fun u => zeroRowG p u j) := by
  unfold zeroRowG gRow
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,tensor]
  exact contDiff_const.mul ((((prim_smooth _ _).mul contDiff_const).mul contDiff_const).sub
    (((prim_smooth _ _).mul contDiff_const).mul contDiff_const))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ} {q L r : ℝ}

theorem phi0_clock_contDiff (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (hF : ∀ t : ℝ, 0<t → t≤1 → ContDiff ℝ 2 (F.force t)) (x : E) :
    ContDiff ℝ 2 (fun z : ℝ×(E×E) => phi0 F hr hr1 z.1 (x,z.2)) := by
  simp_rw [phi0_eq]
  have hA (j : Cube p) : ContDiff ℝ 2 (fun z : ℝ×(E×E) => actualForce F hr hr1 (x,z.2) j) :=
    (actualForce_contDiff F hr hr1 hF (by norm_num) j).comp
      (contDiff_const.prodMk contDiff_snd)
  refine ((contDiff_fst.comp contDiff_snd).add (ContDiff.sum fun j _ => ?_)).prodMk
    ((contDiff_snd.comp contDiff_snd).add (ContDiff.sum fun j _ => ?_))
  · exact ((zeroRowW_smooth p q L r j).comp contDiff_fst).smul (hA j)
  · exact ((zeroRowG_smooth p j).comp contDiff_fst).smul (hA j)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1300000 in
theorem phi0_clock_RN_derivative (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (hF : ∀ t : ℝ, 0<t → t≤1 → ContDiff ℝ 2 (F.force t))
    (x : E) (u : ℝ) {k : NNReal} (hLip : LipschitzWith k (correction F hr hr1 u)) (hk : k<1)
    (z : E×E) :
    let T := fun y : ℝ×(E×E) => phi0 F hr hr1 y.1 (x,y.2)
    let A := fun t => fderiv ℝ (fun w => T (t,w)) z
    let J := fun t => Real.log (referenceDensity z)-Real.log (referenceDensity (T (t,z)))-
      Real.log (A t).det
    HasDerivAt J
      (referenceCovector (T (u,z)) (velocity T (u,z)) -
        LinearMap.trace ℝ (E×E) ((Ring.inverse (A u)).comp
          (fderiv ℝ (fun a => velocity T (u,a)) z)).toLinearMap) u := by
  intro T A J
  have hB := phi0_clock_contDiff F hr hr1 hF x
  have hA (t : ℝ) : fibreJ T (t,z) = A t :=
    fibreJ_eq (hB.differentiable (by norm_num) _)
  let C := fun y : E×E => correction F hr hr1 u (x,y)
  have hC : ContDiff ℝ 2 C := (correction_contDiff F hr hr1 u hF (by norm_num)).comp
    (contDiff_const.prodMk contDiff_id)
  have hLipC : LipschitzWith k C := by
    change LipschitzWith k (correction F hr hr1 u ∘ fun y : E×E => (x,y))
    simpa using hLip.comp ((LipschitzWith.const x).prodMk LipschitzWith.id)
  let D := fderiv ℝ C z
  have hdc := (hC.differentiable (by norm_num) z).hasFDerivAt
  have hD : ‖D‖<1 := (hdc.le_of_lipschitz hLipC).trans_lt
    (show (k:ℝ)<1 by exact_mod_cast hk)
  have hUnit : IsUnit (1-D) := isUnit_one_sub_of_norm_lt_one (x:=D) hD
  let U : (E×E) ≃L[ℝ] (E×E) := ContinuousLinearEquiv.ofUnit hUnit.unit
  have he : (U : (E×E)→L[ℝ](E×E)) = A u := by
    have hd : HasFDerivAt (fun w => T (u,w)) (1-D) z := (hasFDerivAt_id z).sub hdc
    exact hUnit.unit_spec.trans hd.fderiv.symm
  have hpos := (fibreDerivative F hr hr1 u hLip hk
    (fun t ht ht' => (hF t ht ht').of_le (by norm_num)) x z).2
  have hpos' : 0<(fibreJ T (u,z)).det := by rw [hA]; exact hpos
  have hU : fibreJ T (u,z) = (U : (E×E)→L[ℝ](E×E)) := (hA u).trans he.symm
  have hu : Ring.inverse (A u) = (U.symm : (E×E)→L[ℝ](E×E)) := by
    rw [← he]
    exact Ring.inverse_unit hUnit.unit
  have hJ : J = fun t => referencePotential (T (t,z)) - referencePotential z -
      Real.log (fibreJ T (t,z)).det := by
    funext t
    simp only [J,logReferenceDensity_eq,hA]
    ring
  rw [hJ,hu]
  have hh := logDefect_clock (T:=T) (V:=referencePotential) (u:=u) (z:=z)
    hB.contDiffAt (refPotential_derivative (T (u,z))).differentiableAt U hU hpos'
  rwa [(refPotential_derivative (T (u,z))).fderiv] at hh

end
end ColdStartV13.LocalZeroGainClock
