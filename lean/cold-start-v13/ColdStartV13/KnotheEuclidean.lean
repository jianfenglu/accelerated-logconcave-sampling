import ColdStartV13.KnotheRearrangement
import ColdStartV13.EntropyJacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Triangular transport on an arbitrary finite-dimensional Hilbert space -/
namespace ColdStartV13.KnotheEuclidean

open MeasureTheory ProbabilityTheory Set Function InnerProductSpace
open ColdStartV13.PrefixCoordinates ColdStartV13.KnotheRearrangement
open ColdStartV13.GaussianFiberTails ColdStartV13.TriangularCoordinates
open ColdStartV13.EntropyJacobian
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_jet_comp_equiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X ≃L[ℝ] Y) {p : Y → ℝ} (hp : GaussianJetBound p) :
    GaussianJetBound (fun x => p (L x)) := by
  obtain ⟨hP,hpos,C,c,hC,hc,hB⟩ := hp
  let D := max ‖(L : X →L[ℝ] Y)‖ 1
  let A := max ‖(L.symm : Y →L[ℝ] X)‖ 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨hP.comp L.contDiff,fun x => hpos (L x), C*D,c/A^2,by positivity,by positivity,?_⟩
  intro x
  have he := ((hP.differentiable_one (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => p (L y)) x = _ at he
  rw [he]
  have hn₀ := (L.symm : Y →L[ℝ] X).le_opNorm (L x)
  change ‖L.symm (L x)‖ ≤ ‖(L.symm : Y →L[ℝ] X)‖*‖L x‖ at hn₀
  rw [L.symm_apply_apply] at hn₀
  have hn : ‖x‖ ≤ A*‖L x‖ := hn₀.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ (1:ℝ)) (norm_nonneg (L x)))
  have hs := pow_le_pow_left₀ (norm_nonneg x) hn 2
  rw [mul_pow] at hs
  have g0 : ‖x‖^2 / A^2 ≤ ‖L x‖^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hA)).2
    nlinarith only [hs]
  have gE : Real.exp (-c*‖L x‖^2) ≤ Real.exp (-(c/A^2)*‖x‖^2) := by
    apply Real.exp_le_exp.mpr
    calc
      -c*‖L x‖^2 ≤ -c*(‖x‖^2/A^2) := mul_le_mul_of_nonpos_left g0 (by linarith)
      _ = -(c/A^2)*‖x‖^2 := by ring
  have hE : C*Real.exp (-c*‖L x‖^2) ≤ C*Real.exp (-(c/A^2)*‖x‖^2) :=
    mul_le_mul_of_nonneg_left gE hC.le
  have hE' : C*Real.exp (-(c/A^2)*‖x‖^2) ≤
      C*D*Real.exp (-(c/A^2)*‖x‖^2) := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact le_mul_of_one_le_right hC.le (le_max_right _ _)
  apply max_le
  · exact ((le_max_left _ _).trans (hB (L x))).trans (hE.trans hE')
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hCL : ‖fderiv ℝ p (L x)‖ ≤ C*Real.exp (-(c/A^2)*‖x‖^2) :=
      ((le_max_right _ _).trans (hB (L x))).trans hE
    have hLC : ‖(L : X →L[ℝ] Y)‖ ≤ D := le_max_left _ _
    have h := mul_le_mul hCL hLC (norm_nonneg _) (by positivity)
    convert h using 1
    ring

def toVec {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) : E ≃L[ℝ] Vec n :=
  b.repr.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem toVec_apply {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (x : E) (j : Fin n) :
    toVec b x j = inner ℝ (b j) x := b.repr_apply_apply x j

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem toVec_axis {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (j : Fin n) :
    toVec b (b j) = axis j := by
  change (b.repr (b j)).ofLp = _
  rw [b.repr_self,PiLp.ofLp_single]
  rfl

theorem toVec_preserving {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) :
    MeasurePreserving (toVec b) volume volume :=
  (PiLp.volume_preserving_ofLp (Fin n)).comp b.measurePreserving_repr

def weightLaw (p : E → ℝ) := (volume : Measure E).withDensity (fun x => ENNReal.ofReal (p x))

/-- Classical triangular diffeomorphism with full Jacobian sign conditions,
actual Haar-weighted pushforward and no opaque transport premise. -/
theorem triangular_transport_of_gaussian_jet {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    {p q : E → ℝ} (hp : GaussianJetBound p) (hq : GaussianJetBound q)
    (hIp : Integrable p volume) (hIq : Integrable q volume)
    (hMp : ∫ x, p x ∂volume = 1) (hMq : ∫ x, q x ∂volume = 1) :
    ∃ T : E ≃ₜ E, ContDiff ℝ 1 (T : E → E) ∧ ContDiff ℝ 1 (T.symm : E → E) ∧
      (weightLaw p).map T = weightLaw q ∧
      (∀ x, (matrixOf b (fderiv ℝ T x)).IsLowerTriangular) ∧
      (∀ x i, 0 < inner ℝ (b i) (fderiv ℝ T x (b i))) := by
  let L := toVec b
  let H := L.toHomeomorph
  let p' := fun x => p (L.symm x)
  let q' := fun x => q (L.symm x)
  have hP := gaussian_jet_comp_equiv L.symm hp
  have hQ := gaussian_jet_comp_equiv L.symm hq
  have hM := toVec_preserving b
  have hMi := hM.symm H.toMeasurableEquiv
  have hI₀ : Integrable p' volume := (hMi.integrable_comp hp.1.continuous.aestronglyMeasurable).mpr hIp
  have hI₁ : Integrable q' volume := (hMi.integrable_comp hq.1.continuous.aestronglyMeasurable).mpr hIq
  have hm₀ : (∫ y, p' y ∂volume) = 1 :=
    (hMi.integral_comp H.toMeasurableEquiv.symm.measurableEmbedding p).trans hMp
  have hm₁ : (∫ y, q' y ∂volume) = 1 :=
    (hMi.integral_comp H.toMeasurableEquiv.symm.measurableEmbedding q).trans hMq
  obtain ⟨S,hS,hSi,hMap,hTri⟩ := triangular_rearrangement hP hQ hI₀ hI₁ hm₀ hm₁
  let T := (H.trans S).trans H.symm
  have hT : ContDiff ℝ 1 (T : E → E) := L.symm.contDiff.comp (hS.comp L.contDiff)
  have hTi : ContDiff ℝ 1 (T.symm : E → E) := L.symm.contDiff.comp (hSi.comp L.contDiff)
  have hLaw₀ : (weightLaw p).map H = law p' := by
    exact map_weighted_of_preserving H.toMeasurableEquiv hM
      (ENNReal.measurable_ofReal.comp hp.1.continuous.measurable)
  have hLaw₁ : (weightLaw q).map H = law q' := by
    exact map_weighted_of_preserving H.toMeasurableEquiv hM
      (ENNReal.measurable_ofReal.comp hq.1.continuous.measurable)
  have hLawT : (weightLaw p).map T = weightLaw q := by
    rw [show (T : E → E) = H.symm ∘ S ∘ H from rfl,
      ← Measure.map_map H.symm.continuous.measurable (S.continuous.comp H.continuous).measurable,
      ← Measure.map_map S.continuous.measurable H.continuous.measurable,hLaw₀,hMap,← hLaw₁,
      Measure.map_map H.symm.continuous.measurable H.continuous.measurable,
      show (H.symm : Vec n → E) ∘ H = id from funext H.symm_apply_apply,Measure.map_id]
  have hCoord (x : E) (i j : Fin n) :
      inner ℝ (b i) (fderiv ℝ T x (b j)) = coefficient S (L x) i j := by
    have hd₀ := (hS.differentiable_one (L x)).hasFDerivAt.comp x L.hasFDerivAt
    have hd := (L.symm.hasFDerivAt (x:=S (L x))).comp x hd₀
    change HasFDerivAt T _ x at hd
    rw [hd.fderiv,← toVec_apply b,coefficient_eq_fderiv hS.differentiable_one]
    change L (L.symm (fderiv ℝ S (L x) (L (b j)))) i =
      fderiv ℝ S (L x) (axis j) i
    rw [L.apply_symm_apply]
    change fderiv ℝ S (L x) (toVec b (b j)) i = _
    rw [toVec_axis]
  refine ⟨T,hT,hTi,hLawT,?_,?_⟩
  · intro x i j hij
    rw [matrixOf_apply,hCoord]
    exact hTri.1 _ _ _ hij
  · intro x i
    rw [hCoord]
    exact hTri.2 _ _

end
end ColdStartV13.KnotheEuclidean
