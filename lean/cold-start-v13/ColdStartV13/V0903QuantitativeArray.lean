import ColdStartV13.V0903QuantitativeResidual
import ColdStartV13.VisitStackAuxiliaryBPPhysicalScoreIdentity
import ColdStartV13.VisitNativeArrayAffineScore
import ColdStartV13.VisitStackOriginalWeightedPayoffMeasurable
import ColdStartV13.VisitCoefficientInitialMaterial
import ColdStartV13.VisitNativeChronologicalBridge

namespace ColdStartV13.V0903QuantitativeArray
open MeasureTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitJointPhaseWhite (Joint)
open VisitAmbientGainPDE (raw raw_jets)
open VisitSparePhysical (precisionGain)
open VisitActualNativeMomentumEnergy (rawRead observedMark)
open VisitStackAuxiliaryBPObservedMarks (U)
open VisitTerminalActualUpperLaw (pack unpack equiv)
open VisitStackAuxiliaryBPNativeShear (shearAmbient)
open VisitStackAuxiliaryFullLabels (slot M)
open VisitStackAuxiliaryBPAmbientScore (rel)
open ComparisonPhysicalDraws (readBlock)
open V0903QuantitativeResidual (array spatial rootShear)
open scoped ContDiff RealInnerProductSpace Gradient ENNReal
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "T" => State d (n+1)

theorem raw_array (J : X→ℝ) (hJ : Differentiable ℝ J) (p : ℝ) (hβ : precisionGain p≠0)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (pk : ∀z,0<k z) (b : Fin (n+1)→ℝ)
    (C : T≃T) (y : T) :
    array (fderiv ℝ (VisitStackAuxiliaryBPNativeRawCovector.rel J k b) (C.symm y))=
      lift (fun j=>precisionGain p*b j) (observedMark k p b C y) := by
  let x := C.symm y
  let β := precisionGain p
  have hm : observedMark k p b C y=β⁻¹ • VisitGainNativeSpare.momentum k b x := by
    simp only [observedMark,VisitActualPhaseMomentumL2.score,rawRead,VisitGainNativeSpare.momentum,gradient,map_smul,β,x]
  rw [hm,←VisitStackAuxiliaryBPNativeRawCovector.momentum_lift]
  simp only [smul_apply,map_smul,smul_smul,β]
  apply ext_inner_right ℝ
  intro q
  change ⟪array (fderiv ℝ (rel (raw k b) J) x),q⟫_ℝ=_
  rw [array,toDual_symm_apply]
  change fderiv ℝ (rel (raw k b) J) x (0,q)=_
  have hr := raw_jets k hk pk b
  rw [VisitStackAuxiliaryBPAmbientScore.derivative _ hr.1 hr.2 J hJ,map_zero,add_zero,
    ←VisitNativeArrayBilinear.array_covector,VisitNativeArrayAffineScore.raw_array k hk pk,
    inner_sub_left]
  rw [inv_mul_cancel₀ hβ,one_smul]
  change ⟪(lift b) (VisitGainNativeSpare.momentum k b x),q⟫_ℝ - ⟪x.2,q⟫_ℝ + ⟪x.2,q⟫_ℝ =
    ⟪(lift b) (VisitGainNativeSpare.momentum k b x),q⟫_ℝ
  exact sub_add_cancel _ _

/-- The actual upper momentum row stripped of its inherited rank-one
component. In contrast to a single-ancestry test this lives on *every*
array coordinate, including the spare. -/
def E (g : T→ℝ) (J : X→ℝ) (k : Joint X→ℝ) (p : ℝ) (b : Fin (n+1)→ℝ) (C : T≃T) (y : T) : A :=
  array (fderiv ℝ (rel g J) y)-lift (fun j=>precisionGain p*b j) (observedMark k p b C y)

theorem radius_contract {m : ℕ} (r : Fin m→ℝ) (hr : ∀j,r j≠0) (h : ∀j,0≤r j ∧ r j≤1)
    (w : ArraySpace m d) : ‖VisitPhysicalDiagonalMark.scale r hr w‖≤‖w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro j _
  rw [VisitPhysicalDiagonalMark.scale_coord,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [(h j.1).1,(h j.1).2,mul_nonneg (h j.1).1 (sub_nonneg.mpr (h j.1).2)])

/-- The *same* measurable payoff as the whole-tree bound pays E and U.
C and C₀ are linked by the actual shear, not by density-version choice. -/
theorem actual {grid h : ℕ} (C₀ C : State d (M grid h)≃State d (M grid h))
    (hc : ⇑C=shearAmbient (p:=grid) (h:=h) (1/2) ∘ ⇑C₀)
    (g : State d (M grid h)→ℝ) (hg : ContDiff ℝ 2 g) (pg : ∀z,0<g z)
    (J₀ J₁ : X→ℝ) (h₀ : Differentiable ℝ J₀) (h₁ : Differentiable ℝ J₁)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (pk : ∀z,0<k z) (p : ℝ)
    (hβ : precisionGain p≠0) (b : Fin (M grid h)→ℝ)
    (r : Fin (M grid h)→ℝ) (hr : ∀j,r j≠0) (hb : ∀j,0≤r j ∧ r j≤1)
    (y : State d (M grid h)) :
    let L := rootShear (readBlock (slot (p:=grid) (h:=h) none))
    let z := L y
    let f := VisitStackAuxiliaryBPNativeRawCovector.rel J₀ k b
    let F := rel g J₁ ∘ shearAmbient (p:=grid) (h:=h) (1/2)
    let K := fun w=>fderiv ℝ F w-fderiv ℝ f (C₀.symm w)
    ENNReal.ofReal (‖U (g ∘ unpack) J₁ (pack z)‖^2+‖E g J₁ k p b C z‖^2) ≤
      4*(ENNReal.ofReal (‖VisitTerminalRoughSelectedFisher.score k J₀ (rawRead b (C₀.symm y))‖^2)+
        VisitStackOriginalWeightedPayoffMeasurable.cost (VisitPhysicalDiagonalMark.scale r hr) K y) := by
  intro L z f F K
  let O := fderiv ℝ f (C₀.symm y)
  let N := fderiv ℝ (rel g J₁) z
  let R := readBlock (d:=d) (slot (p:=grid) (h:=h) none)
  have hpost : C.symm z=C₀.symm y := by
    apply C.injective
    rw [C.apply_symm_apply,hc,Function.comp_apply,C₀.apply_symm_apply]
    rfl
  have hK : K y=N.comp L-O := by
    have he : F=(rel g J₁) ∘ L := rfl
    dsimp only [K,O,N]
    rw [he,fderiv_comp y ((VisitStackAuxiliaryBPAmbientScore.differentiable _ hg pg _ h₁) _) L.differentiableAt,L.fderiv]
  have hu : spatial O=VisitTerminalRoughSelectedFisher.score k J₀ (rawRead b (C₀.symm y)) := by
    apply ext_inner_right ℝ
    intro a
    rw [spatial,toDual_symm_apply]
    exact VisitStackAuxiliaryBPSelectedSpatial.actual _ h₀ _ (hk.of_le (by norm_num)) pk b _ _
  have hU : spatial N=U (g ∘ unpack) J₁ (pack z) := by
    apply ext_inner_right ℝ
    intro a
    rw [spatial,toDual_symm_apply,VisitStackAuxiliaryBPAmbientScore.position g hg pg J₁ h₁]
    have he : unpack (pack z)=z := (equiv d _).symm_apply_apply z
    rw [he]
    rfl
  have hE : array N-array O=E g J₁ k p b C z := by
    have he := raw_array J₀ h₀ p hβ k hk pk b C z
    rw [hpost] at he
    unfold E
    rw [←he]
  have h := V0903QuantitativeResidual.cost O N R
    (VisitCoefficientInitialMaterial.read_norm _) (VisitPhysicalDiagonalMark.scale r hr) (radius_contract r hr hb)
  change ‖spatial N‖^2+‖array N-array O‖^2≤4*(‖spatial O‖^2+
    (‖spatial (N.comp L-O)‖^2+‖(VisitPhysicalDiagonalMark.scale r hr).symm (array (N.comp L-O))‖^2)) at h
  rw [←hK,hE,hU,hu] at h
  apply (ENNReal.ofReal_le_ofReal h).trans_eq
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  norm_num [VisitStackOriginalWeightedPayoffMeasurable.cost,spatial,array]
end
end ColdStartV13.V0903QuantitativeArray
#assert_standard_axioms ColdStartV13.V0903QuantitativeArray.raw_array
#assert_standard_axioms ColdStartV13.V0903QuantitativeArray.actual
