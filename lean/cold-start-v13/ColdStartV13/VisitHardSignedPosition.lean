import ColdStartV13.VisitPositionMixedScore
import ColdStartV13.VisitRectangularPositionAdjoint
import ColdStartV13.VisitGaussianAbsoluteDensityIntegrable
import ColdStartV13.PolynomialMoment

namespace ColdStartV13.VisitHardSignedPosition
open MeasureTheory ProbabilityTheory Real InnerProductSpace Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitMatrixPositionCutoff (localDiv)
open scoped RealInnerProductSpace Gradient ENNReal

noncomputable section
variable {I K : Type*} [Fintype I] [Fintype K]
local notation "E" => V I
local notation "F" => V K
local notation "S" => E × E

/-- Lebesgue integration by parts under the actual lower joint density;
neither compactly supported tests nor a posterior in the reverse variable
are required. -/
theorem density_ibp (d g : S → ℝ) (hd : Differentiable ℝ d) (hg : Differentiable ℝ g)
    (v : S) :
    let μ := (volume : Measure S).withDensity (fun z => ENNReal.ofReal (exp (d z)))
    Integrable (fun z => fderiv ℝ d z v * g z) μ →
    Integrable (fun z => fderiv ℝ g z v) μ → Integrable g μ →
    (∫ z, fderiv ℝ g z v ∂μ) = -(∫ z, fderiv ℝ d z v * g z ∂μ) := by
  intro μ h1 h2 h3
  let e := fun z => exp (d z)
  have he : Measurable (fun z => ENNReal.ofReal (e z)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp hd.continuous).measurable
  have transI (b : S → ℝ) (hb : Integrable b μ) : Integrable (fun z => e z * b z) volume := by
    have hh := (integrable_withDensity_iff_integrable_smul₀' he.aemeasurable
      (ae_of_all volume (fun z => ENNReal.ofReal_lt_top))).mp hb
    simpa only [ENNReal.toReal_ofReal (exp_nonneg _), smul_eq_mul, e] using hh
  have transE (b : S → ℝ) : (∫ z, b z ∂μ) = ∫ z, e z*b z := by
    rw [show μ = _ from rfl, integral_withDensity_eq_integral_toReal_smul he
      (ae_of_all volume (fun z => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (exp_nonneg _), smul_eq_mul, e]
  have de (z : S) : fderiv ℝ e z v = e z * fderiv ℝ d z v := by
    change fderiv ℝ (fun y => exp (d y)) z v = _
    rw [((hd z).hasFDerivAt.exp).fderiv]
    rfl
  have hL : Integrable (fun z => fderiv ℝ e z v*g z) volume := by
    simpa only [de,mul_assoc] using transI _ h1
  let _ : (volume : Measure S).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hL
    (transI _ h2) (transI _ h3) (fun z _ => (hd z).exp) (fun z _ => hg z)
  simpa only [transE,de,mul_assoc] using hh

/-- The Gaussian reference factor, including its normalizing constant,
is allowed to be any smooth log density in momentum since its position
derivative vanishes. -/
def lowerLog (J G : E → ℝ) (L : S → ℝ) (z : S) : ℝ := G z.2 - J z.1 + L z

def lowerLaw (J G : E → ℝ) (L : S → ℝ) : Measure S :=
  volume.withDensity (fun z => ENNReal.ofReal (exp (lowerLog J G L z)))

def slot (i : I) : S := (std i,0)

theorem lowerLog_slot (J G : E → ℝ) (L : S → ℝ) (hJ : Differentiable ℝ J)
    (hG : Differentiable ℝ G) (hL : Differentiable ℝ L) (z : S) (i : I) :
    fderiv ℝ (lowerLog J G L) z (slot i) =
      ⟪posScore L z,std i⟫_ℝ - ⟪gradient J z.1,std i⟫_ℝ := by
  have h := (((hG z.2).hasFDerivAt.comp z hasFDerivAt_snd).sub
    ((hJ z.1).hasFDerivAt.comp z hasFDerivAt_fst)).add (hL z).hasFDerivAt
  change HasFDerivAt (lowerLog J G L) _ z at h
  have hu : ⟪posScore L z,std i⟫_ℝ = fderiv ℝ L z (slot i) := toDual_symm_apply
  rw [h.fderiv,hu,inner_gradient_left]
  simp [slot,ContinuousLinearMap.comp_apply]
  ring

set_option maxHeartbeats 600000 in
/-- Move the position derivative of the true test to the unweighted
reference adjoint, retaining the correction with its negative sign. -/
theorem hard_signed_lower_identity (J G : E → ℝ) (L : S → ℝ) (hJ : Differentiable ℝ J)
    (hG : Differentiable ℝ G) (hL : Differentiable ℝ L)
    (R : S → E →L[ℝ] F) (f : S → F) (hR : Differentiable ℝ R) (hf : Differentiable ℝ f) :
    let μ := lowerLaw J G L
    let g := fun i z => ⟪f z,R z (std i)⟫_ℝ
    let b := fun i z => ⟪f z,fderiv ℝ R z (slot i) (std i)⟫_ℝ
    let a := fun i z => ⟪fderiv ℝ f z (slot i),R z (std i)⟫_ℝ
    (∀ i, Integrable (g i) μ ∧ Integrable (a i) μ ∧ Integrable (b i) μ ∧
      Integrable (fun z => ⟪gradient J z.1,std i⟫_ℝ*g i z) μ ∧
      Integrable (fun z => ⟪posScore L z,std i⟫_ℝ*g i z) μ) →
    (∫ z, ∑ i, a i z ∂μ) =
      (∫ z, ⟪f z,localDiv (std (I:=I)) (gradient J) (fun x => R (x,z.2)) z.1⟫_ℝ ∂μ) -
      ∫ z, ⟪f z,R z (posScore L z)⟫_ℝ ∂μ := by
  intro μ g b a hi
  let u := fun i (z : S) => ⟪posScore L z,std i⟫_ℝ*g i z
  let j := fun i (z : S) => ⟪gradient J z.1,std i⟫_ℝ*g i z
  have hd : Differentiable ℝ (lowerLog J G L) :=
    ((hG.comp differentiable_snd).sub (hJ.comp differentiable_fst)).add hL
  have row (i : I) : (∫ z, a i z ∂μ) = (∫ z, j i z-b i z ∂μ) - ∫ z, u i z ∂μ := by
    obtain ⟨hg,ha,hb,hj,hu⟩ := hi i
    let V := fun z : S => R z (std i)
    let ev := ContinuousLinearMap.apply ℝ F (std i)
    have hV : Differentiable ℝ V := ev.differentiable.comp hR
    have hV' (z : S) : fderiv ℝ V z (slot i) = fderiv ℝ R z (slot i) (std i) := by
      exact congrArg (fun T : S →L[ℝ] F => T (slot i)) (ev.hasFDerivAt.comp z (hR z).hasFDerivAt).fderiv
    have hg' (z : S) : fderiv ℝ (g i) z (slot i) = b i z+a i z := by
      change fderiv ℝ (fun x => ⟪f x,V x⟫_ℝ) z (slot i) = _
      rw [fderiv_inner_apply ℝ (hf z) (hV z),hV']
    have hprod (z : S) : fderiv ℝ (lowerLog J G L) z (slot i)*g i z = u i z-j i z := by
      rw [lowerLog_slot J G L hJ hG hL,sub_mul]
    have h := density_ibp (lowerLog J G L) (g i) hd (hf.inner ℝ hV) (slot i)
    change Integrable _ μ → Integrable _ μ → Integrable _ μ → _ at h
    simp only [hprod,hg'] at h
    have h' := h (hu.sub hj) (hb.add ha) hg
    change (∫ z, b i z+a i z ∂μ) = -(∫ z, u i z-j i z ∂μ) at h'
    change Integrable (u i) μ at hu
    change Integrable (j i) μ at hj
    rw [integral_add hb ha,integral_sub hu hj] at h'
    rw [integral_sub hj hb]
    linarith
  have huSum (z : S) : ⟪f z,R z (posScore L z)⟫_ℝ = ∑ i, u i z := by
    conv_lhs => rw [←(std (I:=I)).sum_repr' (posScore L z)]
    simp only [map_sum, map_smul, inner_sum,real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => by exact congrArg (fun c : ℝ => c*g i z) (real_inner_comm (posScore L z) (std i))
  have hjSum (z : S) : ⟪f z,localDiv (std (I:=I)) (gradient J) (fun x => R (x,z.2)) z.1⟫_ℝ =
      ∑ i, (j i z-b i z) := by
    have hins : HasFDerivAt (fun x : E => (x,z.2)) (ColdStartV13.VisitRelativeScoreSlots.left (M:=E)) z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    have hd' := ((hR z).hasFDerivAt.comp z.1 hins).fderiv
    change fderiv ℝ (fun x => R (x,z.2)) z.1 = _ at hd'
    simp only [localDiv,inner_sum,inner_sub_right,real_inner_smul_right,hd']
    rfl
  simp only [huSum,hjSum]
  have hJB (i : I) : Integrable (fun z => j i z-b i z) μ := ((hi i).2.2.2.1).sub (hi i).2.2.1
  have hU (i : I) : Integrable (u i) μ := (hi i).2.2.2.2
  rw [integral_finsetSum _ (fun i _ => (hi i).2.1),
    integral_finsetSum _ (fun i _ => hJB i),
    integral_finsetSum _ (fun i _ => hU i),←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => row i)

end
end ColdStartV13.VisitHardSignedPosition
#print axioms ColdStartV13.VisitHardSignedPosition.density_ibp
#print axioms ColdStartV13.VisitHardSignedPosition.hard_signed_lower_identity
