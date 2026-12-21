import ColdStartV13.ClockWeightedSkew
import ColdStartV13.VisitFullArrayMomentumScore
/-! The third clause of Eq. (gain) is the pointwise physical continuity
equation. The Gaussian reference factor is retained; a symmetric
second derivative cancels against the actual skew generator. -/
namespace ColdStartV13.VisitRankOneGainVelocity
open Real Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitFullArrayMomentumScore ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.ClockWeightedSkew
open scoped ContDiff InnerProduct Topology
noncomputable section
variable {I Y : Type*} [Fintype I]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I

def skewGain (J D : X→L[ℝ]Y) : Y→L[ℝ]Y :=
  D.comp J.adjoint - J.comp D.adjoint

def gainArrayDensity (μ : Measure X) (J : X→L[ℝ]Y) (b : ℝ) (A : Y) : ℝ :=
  HeatEquation.prefactor Y 1*exp (arrayRelativeLog μ J b A-‖A‖^2/2)

def actualGainVelocity (μ : Measure X) (J D : X→L[ℝ]Y) (b : ℝ) (A : Y) : Y :=
  arrayColumn D b (fullMark μ b (J.adjoint A))

def classicalDiv (f : Y→Y) (A : Y) : ℝ :=
  ∑ i, inner ℝ (fderiv ℝ f A (stdOrthonormalBasis ℝ Y i)) (stdOrthonormalBasis ℝ Y i)

theorem true_gain_array_density (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X) {b : ℝ} (hb : b^2<1) :
    arrayLaw μ J b = (volume : Measure Y).withDensity (fun A => ENNReal.ofReal (gainArrayDensity μ J b A)) := by
  let g := fun A : Y => ENNReal.ofReal (HeatEquation.prefactor Y 1*exp (-‖A‖^2/2))
  let f := fun A : Y => ENNReal.ofReal (exp (arrayRelativeLog μ J b A))
  have hΓ : stdGaussian Y = (volume : Measure Y).withDensity g := by
    have he := ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity.map_sqrt_smul_stdGaussian_eq_withDensity
      (E:=Y) 1 zero_lt_one
    rw [Real.sqrt_one,show (fun x : Y => (1:ℝ) • x)=_root_.id from funext (fun y => one_smul ℝ y),
      Measure.map_id] at he
    simpa only [g,HeatEquation.prefactor,mul_one,one_mul,mul_comm] using he
  have hf : Measurable f :=
    ((ell_contDiff μ hb).continuous.comp J.adjoint.continuous).measurable.exp.ennreal_ofReal
  have hg : Measurable g := by unfold g; fun_prop
  rw [actual_array_relative_density μ J hJ hb]
  change (stdGaussian Y).withDensity f = _
  rw [hΓ,← withDensity_mul _ hg hf]
  congr 1
  funext A
  change ENNReal.ofReal (HeatEquation.prefactor Y 1*exp (-‖A‖^2/2)) *
    ENNReal.ofReal (exp (arrayRelativeLog μ J b A)) = ENNReal.ofReal (gainArrayDensity μ J b A)
  rw [← ENNReal.ofReal_mul (by unfold HeatEquation.prefactor; positivity)]
  unfold gainArrayDensity
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring_nf

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem skewGain_adjoint (J D : X→L[ℝ]Y) : (skewGain J D).adjoint = -skewGain J D := by
  unfold skewGain
  rw [map_sub,adjoint_comp,adjoint_comp,adjoint_adjoint,adjoint_adjoint,neg_sub]

omit [MeasurableSpace Y] [BorelSpace Y] in
set_option maxHeartbeats 650000 in
/-- The actual changing array density has the continuity velocity
dot(mβ) zβ, not an unconstrained conditional hidden velocity. The
orthogonality premise is the literal derivative of a unit scalar
column, lifted into the array. -/
theorem actual_gain_velocity_continuity (μ : Measure X) [IsProbabilityMeasure μ]
    (L : ℝ→X→L[ℝ]Y) {t b : ℝ} (hb0 : 0<b) (hb : b^2<1) (D : X→L[ℝ]Y)
    (hL : HasDerivAt L D t)
    (hJ : (L t).adjoint.comp (L t)=ContinuousLinearMap.id ℝ X)
    (hT : D.adjoint.comp (L t)=0)
    (A : Y) :
    HasDerivAt (fun s => gainArrayDensity μ (L s) b A)
      (- classicalDiv (fun y => gainArrayDensity μ (L t) b y • actualGainVelocity μ (L t) D b y) A) t := by
  let J := L t
  let K := skewGain J D
  let W := arrayRelativeLog μ J b
  let F := fun y : Y => (toDual ℝ Y).symm (fderiv ℝ W y)
  let G := fun y : Y => gainArrayDensity μ J b y
  let Q := fun y : Y => ‖y‖^2/2
  let e := stdOrthonormalBasis ℝ Y
  let T := (toDual ℝ Y).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hW : ContDiff ℝ 2 W := (ell_contDiff μ hb).comp J.adjoint.contDiff
  have hK : K.adjoint=-K := skewGain_adjoint J D
  have hT' : J.adjoint.comp D=0 := by
    have h := congrArg ContinuousLinearMap.adjoint hT
    simpa only [adjoint_comp,adjoint_adjoint,map_zero] using h
  have hKJ (z : X) : K (J z)=D z := by
    unfold K skewGain
    simp only [sub_apply,comp_apply,show J.adjoint (J z)=z from DFunLike.congr_fun hJ z,
      show D.adjoint (J z)=0 from DFunLike.congr_fun hT z,map_zero,sub_zero]
  have hDJ (z : Y) : J.adjoint (K z)=-(D.adjoint z) := by
    unfold K skewGain
    simp only [sub_apply,comp_apply,map_sub,show J.adjoint (J (D.adjoint z))=D.adjoint z from
      DFunLike.congr_fun hJ _,show J.adjoint (D (J.adjoint z))=0 from
      DFunLike.congr_fun hT' _,zero_sub]
  have hFA (z : Y) : F z=J (b • fullMark μ b (J.adjoint z)) := by
    unfold F W
    rw [actual_array_score_eq μ J hb0 hb]
    simp only [arrayColumn,smul_apply,map_smul]
  have hFlux (z : Y) : actualGainVelocity μ J D b z=K (F z) := by
    unfold actualGainVelocity
    rw [hFA,hKJ]
    simp only [arrayColumn,smul_apply,map_smul]
  have hQ (z : Y) : HasFDerivAt Q (innerSL ℝ z) z := by
    have h := (hasFDerivAt_id z).norm_sq.const_mul (1/2:ℝ)
    have h' := h.congr_of_eventuallyEq (Eventually.of_forall fun w => by
      change ‖w‖^2/2 = (1/2:ℝ)*‖w‖^2
      ring)
    refine h'.congr_fderiv ?_
    ext w
    simp only [smul_apply,comp_apply,id_apply,innerSL_apply_apply,smul_eq_mul,id_eq]
    ring_nf
  have hGD : HasFDerivAt G (G A • (fderiv ℝ W A-innerSL ℝ A)) A := by
    have h := ((((hW.differentiable (by norm_num) A).hasFDerivAt).sub (hQ A)).exp).const_mul
      (HeatEquation.prefactor Y 1)
    have h' := h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    refine h'.congr_fderiv ?_
    ext w
    change HeatEquation.prefactor Y 1*(exp (W A-Q A)*
      (fderiv ℝ W A w-innerSL ℝ A w)) =
      (HeatEquation.prefactor Y 1*exp (W A-Q A))*(fderiv ℝ W A w-innerSL ℝ A w)
    exact (mul_assoc _ _ _).symm
  have hHD := ((hW.fderiv_right (m:=1) (by norm_num)).differentiable_one A).hasFDerivAt
  have hFD : HasFDerivAt F (T.comp (fderiv ℝ (fderiv ℝ W) A)) A :=
    T.hasFDerivAt.comp A hHD
  have hKD := K.hasFDerivAt.comp A hFD
  have hJt := hGD.smul hKD
  have hKalt (x y : Y) : inner ℝ (K x) y = -inner ℝ x (K y) := by
    rw [← K.adjoint_inner_right,hK,neg_apply,inner_neg_right]
  let H := fderiv ℝ (fderiv ℝ W) A
  have hH : ∀ x y, H x y=H y x := fun x y =>
    hW.contDiffAt.isSymmSndFDerivAt (by norm_num) x y
  have hSk (i j : Fin (Module.finrank ℝ Y)) :
      e.toBasis.coord i (K (e j)) = -e.toBasis.coord j (K (e i)) := by
    change e.toBasis.repr (K (e j)) i = -e.toBasis.repr (K (e i)) j
    simp only [e.coe_toBasis_repr_apply,e.repr_apply_apply]
    rw [← K.adjoint_inner_left,hK,neg_apply,inner_neg_left,real_inner_comm]
  have hZ : (∑ i,H (e i) (K (e i)))=0 := skew_hessian_zero e.toBasis K hSk H hH
  have hJsum : (∑ i,inner ℝ (K (T (H (e i)))) (e i))=0 := by
    have hh (i : Fin (Module.finrank ℝ Y)) :
        inner ℝ (K (T (H (e i)))) (e i) = -(H (e i) (K (e i))) := by
      rw [hKalt]
      change -inner ℝ ((toDual ℝ Y).symm (H (e i))) (K (e i)) = _
      rw [toDual_symm_apply]
    simp_rw [hh,Finset.sum_neg_distrib,hZ,neg_zero]
  have hDiv : classicalDiv (fun y => G y • actualGainVelocity μ J D b y) A =
      G A * inner ℝ (K A) (F A) := by
    unfold classicalDiv
    simp_rw [hFlux]
    have hDflux := hJt.fderiv
    change fderiv ℝ (fun y => G y • K (F y)) A = _ at hDflux
    rw [hDflux]
    change (∑ i,inner ℝ _ (e i))=_
    simp only [add_apply,smulRight_apply,smul_apply,comp_apply,sub_apply,smul_eq_mul,
      inner_add_left,real_inner_smul_left,Function.comp_apply]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,hJsum,mul_zero,zero_add]
    have hi (i : Fin (Module.finrank ℝ Y)) :
        fderiv ℝ W A (e i) - innerSL ℝ A (e i) = inner ℝ (F A-A) (e i) := by
      rw [inner_sub_left,innerSL_apply_apply,toDual_symm_apply]
    change (∑ i, G A*(fderiv ℝ W A (e i)-innerSL ℝ A (e i))*
      inner ℝ (K (F A)) (e i)) = _
    simp_rw [hi,mul_assoc]
    rw [←Finset.mul_sum]
    congr 1
    have hParseval := e.sum_inner_mul_inner (F A-A) (K (F A))
    have he (i : Fin (Module.finrank ℝ Y)) : inner ℝ (K (F A)) (e i)=inner ℝ (e i) (K (F A)) :=
      real_inner_comm _ _
    simp_rw [he]
    rw [hParseval,inner_sub_left]
    have h0 : inner ℝ (F A) (K (F A))=0 := by
      nlinarith only [hKalt (F A) (F A),real_inner_comm (F A) (K (F A))]
    have h1 : -inner ℝ A (K (F A)) = inner ℝ (K A) (F A) := (hKalt A (F A)).symm
    rw [h0,zero_sub,h1]
  let adj : (X→L[ℝ]Y) →L[ℝ] (Y→L[ℝ]X) :=
    (ContinuousLinearMap.adjoint : (X→L[ℝ]Y) ≃ₗᵢ[ℝ] (Y→L[ℝ]X)).toContinuousLinearEquiv.toContinuousLinearMap
  have hAdj : HasDerivAt (fun s => (L s).adjoint) D.adjoint t := adj.hasFDerivAt.comp_hasDerivAt t hL
  have hTime := (ContinuousLinearMap.apply ℝ X A).hasFDerivAt.comp_hasDerivAt t hAdj
  have hTime' := ((ell_contDiff μ hb).differentiable (by norm_num) (J.adjoint A)).hasFDerivAt.comp_hasDerivAt t hTime
  have hTime0 : HasDerivAt (fun s => gainArrayDensity μ (L s) b A)
      (G A * fderiv ℝ (ell μ b) (J.adjoint A) (D.adjoint A)) t := by
    have hh := ((hTime'.sub_const (Q A)).exp).const_mul (HeatEquation.prefactor Y 1)
    have h' := hh.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    refine h'.congr_deriv ?_
    change HeatEquation.prefactor Y 1*(exp (W A-Q A)*
      fderiv ℝ (ell μ b) (J.adjoint A) (D.adjoint A)) = _
    exact (mul_assoc _ _ _).symm
  refine hTime0.congr_deriv ?_
  change _ = -classicalDiv (fun y => G y • actualGainVelocity μ J D b y) A
  rw [hDiv,hFA,←J.adjoint_inner_left,hDJ,inner_neg_left]
  have hz : b • fullMark μ b (J.adjoint A) =
      (toDual ℝ X).symm (fderiv ℝ (ell μ b) (J.adjoint A)) := by
    unfold fullMark
    rw [smul_smul,mul_inv_cancel₀ hb0.ne',one_smul]
  rw [hz,real_inner_comm ((toDual ℝ X).symm _) (D.adjoint A),toDual_symm_apply]
  ring_nf

end
end ColdStartV13.VisitRankOneGainVelocity
open ColdStartV13.VisitRankOneGainVelocity
