import ColdStartV13.VisitActualPositionSourceLaw
import ColdStartV13.VisitObservedPhaseDensityEnvelope
namespace ColdStartV13.VisitMovingGainScore
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply ColdStartV13.VisitJointPhaseWhite
noncomputable section
set_option maxHeartbeats 1000000

theorem adjoint_velocity {n d : ℕ} (c : ℝ→Fin n→ℝ) (v : Fin n→ℝ) (t : ℝ)
    (hv : ∀ i, HasDerivAt (fun s => c s i) (v i) t) (A : ArraySpace n d) :
    HasDerivAt (fun s => (lift (c s)).adjoint A) ((lift v).adjoint A) t := by
  let I := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  let V := fun s (i : Fin d) => ∑ j, c s j*A (j,i)
  let Y := fun (i : Fin d) => ∑ j, v j*A (j,i)
  have hY : HasDerivAt V Y t := hasDerivAt_pi.2 (fun i => by
    convert (HasDerivAt.sum (u:=Finset.univ) (fun j _ => (hv j).mul_const (A (j,i)))) using 1
    funext s; simp only [V,Finset.sum_apply])
  have h := I.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hY
  convert h using 1
  · funext s; ext i; exact adjoint_apply_coord _ _ _
  · ext i; exact adjoint_apply_coord _ _ _

def readL {n d : ℕ} (q : Fin n→ℝ) : (Space d×ArraySpace n d) →L[ℝ] Joint (Space d) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ _ _).prod ((lift q).adjoint.comp (ContinuousLinearMap.snd ℝ _ _)))
def velL {n d : ℕ} (q : Fin n→ℝ) : (Space d×ArraySpace n d) →L[ℝ] Joint (Space d) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm.toContinuousLinearMap.comp
    ((0 : (Space d×ArraySpace n d)→L[ℝ]Space d).prod ((lift q).adjoint.comp (ContinuousLinearMap.snd ℝ _ _)))

/-- Pointwise likelihood material at a pure change of the observed
gain, with no unverified derivative of a conditional density. -/
theorem likelihood_velocity {n d : ℕ} (k : Joint (Space d)→ℝ) (hk : Differentiable ℝ k)
    (hp : ∀ y,0 < k y) (c : ℝ→Fin n→ℝ) (v : Fin n→ℝ) (t : ℝ)
    (hv : ∀ i, HasDerivAt (fun s => c s i) (v i) t) (z : Space d×ArraySpace n d) :
    HasDerivAt (fun s => Real.log (k (readL (c s) z)))
      ((fderiv ℝ (fun y => Real.log (k y)) (readL (c t) z)) (velL v z)) t := by
  let W := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm
  have h := W.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t z.1).prodMk (adjoint_velocity c v t hv z.2))
  exact (((hk _).log (hp _).ne').hasFDerivAt).comp_hasDerivAt t h

theorem likelihood_velocity_growth {n d : ℕ} (k : Joint (Space d)→ℝ) (hk : Differentiable ℝ k)
    (hp : ∀ y,0 < k y) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ y, ‖fderiv ℝ (fun x => Real.log (k x)) y‖ ≤ B*(1+‖y‖))
    (c : ℝ→Fin n→ℝ) (v : Fin n→ℝ) (t : ℝ)
    (hv : ∀ i, HasDerivAt (fun s => c s i) (v i) t) :
    ∃ K > (0:ℝ), ∀ z : Space d×ArraySpace n d,
      |deriv (fun s => Real.log (k (readL (c s) z))) t| ≤ K*(1+‖z‖)^2 := by
  let L := readL (d:=d) (c t)
  let A := velL (d:=d) v
  refine ⟨(B+1)*(1+‖L‖)*(1+‖A‖),by positivity,?_⟩
  intro z
  rw [(likelihood_velocity k hk hp c v t hv z).deriv,← Real.norm_eq_abs]
  let D := fderiv ℝ (fun x => Real.log (k x)) (L z)
  have hL : 1 + ‖L z‖ ≤ (1+‖L‖)*(1+‖z‖) := by
    nlinarith [L.le_opNorm z, norm_nonneg L,norm_nonneg z]
  have hA : ‖A z‖ ≤ (1+‖A‖)*(1+‖z‖) := by
    nlinarith [A.le_opNorm z, norm_nonneg A,norm_nonneg z]
  calc
    ‖D (A z)‖ ≤ ‖D‖*‖A z‖ := D.le_opNorm _
    _ ≤ (B*(1+‖L z‖))*‖A z‖ := mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
    _ ≤ ((B+1)*((1+‖L‖)*(1+‖z‖)))*((1+‖A‖)*(1+‖z‖)) := by
      gcongr
      linarith
    _ = (B+1)*(1+‖L‖)*(1+‖A‖)*(1+‖z‖)^2 := by ring
end
end ColdStartV13.VisitMovingGainScore
#print axioms ColdStartV13.VisitMovingGainScore.likelihood_velocity_growth