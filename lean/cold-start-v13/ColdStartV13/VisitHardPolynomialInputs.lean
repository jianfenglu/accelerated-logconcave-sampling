import ColdStartV13.VisitHardSignedPosition
import ColdStartV13.VisitAdjointDensityMoment
import ColdStartV13.PolynomialMoment
import ColdStartV13.VisitPositionClockMarker
import ColdStartV13.VisitActualGramField
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

namespace ColdStartV13.VisitHardPolynomialInputs
open MeasureTheory ProbabilityTheory Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitHardSignedPosition
open ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitPositionClockMarker (momentumBlock momentumSlot)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv)
open private starL from ColdStartV13.VisitActualGramField
open scoped RealInnerProductSpace Gradient ENNReal
noncomputable section

section Growth
variable {X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def Poly {T D : Type*} [Norm T] [Norm D] (f : T → D) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ x, ‖f x‖ ≤ C*(1+‖x‖)^n

omit [NormedSpace ℝ X] in
theorem poly_linear (L : E →L[ℝ] F) {f : X → E} (hf : Poly f) : Poly (fun z => L (f z)) := by
  obtain ⟨C,hC,n,h⟩ := hf
  exact ⟨‖L‖*C,mul_nonneg (norm_nonneg _) hC,n,fun z =>
    (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (h z) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)⟩

omit [NormedSpace ℝ X] in
theorem poly_bilinear (L : E →L[ℝ] F →L[ℝ] G) {f : X → E} {g : X → F}
    (hf : Poly f) (hg : Poly g) : Poly (fun z => L (f z) (g z)) := by
  obtain ⟨C,hC,n,h⟩ := hf
  obtain ⟨D,hD,m,k⟩ := hg
  refine ⟨‖L‖*C*D,by positivity,n+m,fun z => ?_⟩
  have hc := (L (f z)).le_opNorm (g z)
  have hb := L.le_opNorm (f z)
  have h1 := mul_le_mul_of_nonneg_right hb (norm_nonneg (g z))
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (h z) (norm_nonneg L)) (k z)
    (norm_nonneg _) (by positivity)
  exact (hc.trans (h1.trans h2)).trans_eq (by rw [pow_add]; ring)

omit [NormedSpace ℝ X] [NormedSpace ℝ E] in
theorem poly_add {f g : X → E} (hf : Poly f) (hg : Poly g) : Poly (fun z => f z+g z) := by
  obtain ⟨C,hC,n,h⟩ := hf
  obtain ⟨D,hD,m,k⟩ := hg
  refine ⟨C+D,by positivity,n+m,fun z => ?_⟩
  have h₁ : 1 ≤ 1+‖z‖ := by linarith [norm_nonneg z]
  have hn := pow_le_pow_right₀ h₁ (Nat.le_add_right n m)
  have hm := pow_le_pow_right₀ h₁ (Nat.le_add_left m n)
  exact ((norm_add_le _ _).trans (add_le_add ((h z).trans (mul_le_mul_of_nonneg_left hn hC))
    ((k z).trans (mul_le_mul_of_nonneg_left hm hD)))).trans_eq (by ring)

def C1Poly (f : X → E) := ContDiff ℝ 1 f ∧ Poly f ∧ Poly (fderiv ℝ f)

theorem c1poly_linear (L : E →L[ℝ] F) {f : X → E} (hf : C1Poly f) :
    C1Poly (fun z => L (f z)) := by
  obtain ⟨hC,h,hD⟩ := hf
  refine ⟨L.contDiff.comp hC,poly_linear L h,?_⟩
  let T := (compL ℝ X E F) L
  have hEq : fderiv ℝ (fun z => L (f z)) = fun z => T (fderiv ℝ f z) :=
    funext fun z => (L.hasFDerivAt.comp z (hC.differentiable_one z).hasFDerivAt).fderiv
  rw [hEq]
  exact poly_linear T hD

theorem c1poly_bilinear (L : E →L[ℝ] F →L[ℝ] G) {f : X → E} {g : X → F}
    (hf : C1Poly f) (hg : C1Poly g) : C1Poly (fun z => L (f z) (g z)) := by
  obtain ⟨hfC,hf,hdf⟩ := hf
  obtain ⟨hgC,hg,hdg⟩ := hg
  refine ⟨(L.contDiff.comp hfC).clm_apply hgC,poly_bilinear L hf hg,?_⟩
  rw [show fderiv ℝ (fun y => L (f y) (g y)) = _ from funext fun z =>
    L.fderiv_of_bilinear (hfC.differentiable_one z) (hgC.differentiable_one z)]
  exact poly_add (poly_bilinear (L.precompR X) hf hdg) (poly_bilinear (L.precompL X) hdf hg)

end Growth

variable {I K : Type*} [Fintype I] [Fintype K]
local notation "X" => V I
local notation "F" => V K
local notation "S" => (X×X)

theorem lower_primitive_integrable (J G : X → ℝ) (L : S → ℝ) {b C : ℝ}
    (hb : 0<b) (hC : 0≤C)
    (htail : ∀ᵐ z ∂(volume : Measure S),
      exp (lowerLog J G L z) ≤ C*exp (-b*‖z‖^2))
    {f : S → ℝ} (hcf : Continuous f) (hf : Poly f) : Integrable f (lowerLaw J G L) := by
  let q := fun z => ENNReal.ofReal (exp (lowerLog J G L z))
  have hh := VisitAdjointDensityMoment.pair_density_exponential_moment hb hC q
    (htail.mono fun _ hz => ENNReal.ofReal_le_ofReal hz)
  obtain ⟨D,_,n,h⟩ := hf
  exact PolynomialMoment.integrable_of_growth hh hcf.stronglyMeasurable.aestronglyMeasurable n (ae_of_all _ h)

set_option maxSynthPendingDepth 16 in
/-- On the unmodified Gibbs joint density, all five integrability
requirements of the reference signed identity follow from the ordinary
first polynomial jets of the rows/test, and polynomial position scores. -/
theorem lower_signed_from_growth (J G : X → ℝ) (L : S → ℝ) (hJ : ContDiff ℝ 1 J)
    (hG : Differentiable ℝ G) (hL : ContDiff ℝ 2 L)
    (R : S → X →L[ℝ] F) (f : S → F) (hR : C1Poly R) (hf : C1Poly f)
    (hj : Poly (fun z : S => gradient J z.1)) (hu : Poly (posScore L))
    {b C : ℝ} (hb : 0<b) (hC : 0≤C)
    (htail : ∀ᵐ z ∂(volume : Measure S), exp (lowerLog J G L z) ≤ C*exp (-b*‖z‖^2)) :
    let μ := lowerLaw J G L
    (∫ z, ∑ i, ⟪fderiv ℝ f z (slot i),R z (std i)⟫_ℝ ∂μ) =
      (∫ z, ⟪f z,localDiv (std (I:=I)) (gradient J) (fun x => R (x,z.2)) z.1⟫_ℝ ∂μ) -
      ∫ z, ⟪f z,R z (posScore L z)⟫_ℝ ∂μ := by
  intro μ
  apply hard_signed_lower_identity J G L hJ.differentiable_one hG (hL.differentiable (by norm_num))
    R f hR.1.differentiable_one hf.1.differentiable_one
  intro i
  let V := fun z => R z (std i)
  let D := fun z => (fderiv ℝ R z (slot i)) (std i)
  let df := fun z => fderiv ℝ f z (slot i)
  let T := fun z => ⟪f z,V z⟫_ℝ
  let AR := ContinuousLinearMap.apply ℝ F (std i)
  let ADR := AR.comp (ContinuousLinearMap.apply ℝ (X→L[ℝ]F) (slot i))
  let AF := ContinuousLinearMap.apply ℝ F (slot i)
  have v := poly_linear AR hR.2.1
  have d := poly_linear ADR hR.2.2
  have dfp := poly_linear AF hf.2.2
  have t := poly_bilinear (innerSL ℝ (E:=F)) hf.2.1 v
  have j := poly_linear (innerSL ℝ (std i)) hj
  have u := poly_linear (innerSL ℝ (std i)) hu
  have cV : Continuous V := AR.continuous.comp hR.1.continuous
  have cD : Continuous D := ADR.continuous.comp (hR.1.continuous_fderiv one_ne_zero)
  have cf : Continuous df := AF.continuous.comp (hf.1.continuous_fderiv one_ne_zero)
  have cT : Continuous T := hf.1.continuous.inner cV
  have cj : Continuous (fun z : S => gradient J z.1) :=
    ((toDual ℝ X).symm.continuous.comp (hJ.continuous_fderiv one_ne_zero)).comp continuous_fst
  have cu := (posScore_smooth L hL).continuous
  let hi := fun (g : S → ℝ) (hc : Continuous g) (hg : Poly g) =>
    lower_primitive_integrable J G L hb hC htail hc hg
  refine ⟨hi _ cT t, hi _ (cf.inner cV) (poly_bilinear (innerSL ℝ (E:=F)) dfp v),
    hi _ (hf.1.continuous.inner cD) (poly_bilinear (innerSL ℝ (E:=F)) hf.2.1 d),?_,?_⟩
  · simp_rw [real_inner_comm (std i) (gradient J _)]
    exact hi _ ((((innerSL ℝ (std i)).continuous.comp cj)).mul cT)
      (poly_bilinear (ContinuousLinearMap.mul ℝ ℝ) j t)
  · simp_rw [real_inner_comm (std i) (posScore L _)]
    exact hi _ ((((innerSL ℝ (std i)).continuous.comp cu)).mul cT)
      (poly_bilinear (ContinuousLinearMap.mul ℝ ℝ) u t)

section Fst
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
omit [NormedSpace ℝ Y] in
theorem poly_fst {f : X→Y} (h : Poly f) : Poly (fun z : S => f z.1) := by
  obtain ⟨C,hC,n,h⟩ := h
  exact ⟨C,hC,n,fun z => (h z.1).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le z) 1) n) hC)⟩

theorem c1poly_fst {f : X→Y} (h : C1Poly f) : C1Poly (fun z : S => f z.1) := by
  let frst := fst ℝ X X
  let pre := (compL ℝ S X Y).flip frst
  have he : fderiv ℝ (fun z : S => f z.1) = fun z => pre (fderiv ℝ f z.1) :=
    funext fun z => ((h.1.differentiable_one z.1).hasFDerivAt.comp z (frst.hasFDerivAt)).fderiv
  refine ⟨h.1.comp contDiff_fst,poly_fst h.2.1,?_⟩
  rw [he]
  exact poly_linear pre (poly_fst h.2.2)
end Fst

private theorem raw_shift_jet (N : X → F →L[ℝ] X) (w : S → X) (hw : Differentiable ℝ w)
    (z : S) : fderiv ℝ (fun o => (N z.1).adjoint (w (z.1,o))) z.2 =
      (N z.1).adjoint.comp (momentumBlock w z) := by
  have hin : HasFDerivAt (fun o : X => (z.1,o)) (VisitRelativeScoreSlots.right (P:=X)) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  exact ((N z.1).adjoint.hasFDerivAt.comp z.2 ((hw z).hasFDerivAt.comp z.2 hin)).fderiv

set_option maxHeartbeats 690000 in
/-- The literal Gibbs hard summand has the signed decomposition under
only the manuscript's Gaussian density bound and polynomial raw jets.
None of the individual IBP integrability or mixed-product hypotheses is
assumed, and no bounded test or dimension loss is inserted. -/
theorem actual_lower_hard_from_gaussian (J G : X → ℝ) (L : S → ℝ)
    (hJ : C1Poly J) (hG : Differentiable ℝ G) (hL : ContDiff ℝ 2 L)
    (hLog : Poly (fderiv ℝ L)) (hW : ContDiff ℝ 2 (momScore L))
    (hD₁ : Poly (fderiv ℝ (momScore L))) (hD₂ : Poly (fderiv ℝ (fderiv ℝ (momScore L))))
    (N : X → F →L[ℝ] X) (hN : C1Poly N) (f : S → F) (hf : C1Poly f)
    {b C : ℝ} (hb : 0<b) (hC : 0≤C)
    (htail : ∀ᵐ z ∂(volume : Measure S), exp (lowerLog J G L z) ≤ C*exp (-b*‖z‖^2)) :
    let μ := lowerLaw J G L
    let w := momScore L
    let R := fun z : S => (N z.1).adjoint.comp (momentumBlock w z)
    (∫ z, ∑ i, ⟪fderiv ℝ f z (slot i),fderiv ℝ (fun o => (N z.1).adjoint (w (z.1,o))) z.2 (std i)⟫_ℝ ∂μ) =
      (∫ z, ⟪f z,localDiv (std (I:=I)) (gradient J) (fun x => R (x,z.2)) z.1⟫_ℝ ∂μ) -
      ∫ z, ⟪N z.1 (f z),momentumBlock w z (posScore L z)⟫_ℝ ∂μ := by
  intro μ w R
  have hQ : C1Poly (momentumBlock w) :=
    c1poly_linear (momentumSlot (I:=I)) ⟨hW.fderiv_right (m:=1) (by norm_num),hD₁,hD₂⟩
  have hR : C1Poly R := c1poly_bilinear (compL ℝ X X F)
    (c1poly_linear (starL : (F→L[ℝ]X)→L[ℝ](X→L[ℝ]F)) (c1poly_fst hN)) hQ
  have hj := poly_fst (poly_linear (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap hJ.2.2)
  have hu := poly_linear (siteGradient (VisitRelativeScoreSlots.left (M:=X))) hLog
  have hM (z : S) : fderiv ℝ (fun o => (N z.1).adjoint (w (z.1,o))) z.2 = R z :=
    raw_shift_jet N w (hW.differentiable (by norm_num)) z
  have hC' (z : S) : ⟪N z.1 (f z),momentumBlock w z (posScore L z)⟫_ℝ =
      ⟪f z,R z (posScore L z)⟫_ℝ := by rw [←(N z.1).adjoint_inner_right]; rfl
  simp_rw [hM,hC']
  exact lower_signed_from_growth J G L hJ.1 hG hL R f hR hf hj hu hb hC htail

end
end ColdStartV13.VisitHardPolynomialInputs
#print axioms ColdStartV13.VisitHardPolynomialInputs.lower_signed_from_growth
#print axioms ColdStartV13.VisitHardPolynomialInputs.actual_lower_hard_from_gaussian
