import ColdStartV13.V13GainPhysicalC
import ColdStartV13.ImplicitRowBlockHessian

/-!
# Exact zero-padding of the angular C operators

Convert the source rectangular force and gain operators to square
operators without changing the signed prefix, skew term, or endpoint.
This is an equality, not an estimate or a change of the readout law.
-/
namespace ColdStartV13.V13GainCPadding

open Finset Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.V13GainPhysicalC

noncomputable section

variable {ι : Type} [Fintype ι]

abbrev X := V (Option Bool×ι)

def inj : V ι→L[ℝ]X (ι:=ι) := includeBlock none

def proj : X (ι:=ι)→L[ℝ]V ι := projectBlock none

@[simp] theorem proj_inj (x : V ι) :
    (projectBlock (B:=Option Bool) none) ((includeBlock (B:=Option Bool) none) x)=x :=
  project_includeBlock none x

@[simp] theorem proj_comp_inj : (proj (ι:=ι)).comp inj = ContinuousLinearMap.id ℝ (V ι) := by
  ext1 x
  exact proj_inj x

theorem inj_adjoint : (inj (ι:=ι)).adjoint = proj := by
  ext1 x
  apply ext_inner_left ℝ
  intro v
  rw [adjoint_inner_right]
  change inner ℝ (includeBlock (B:=Option Bool) none v) x =
    inner ℝ v (projectBlock (B:=Option Bool) none x)
  rw [PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_prod_type]
  rw [Fintype.sum_option]
  simp [includeBlock_apply,projectBlock_apply]

theorem proj_adjoint : (proj (ι:=ι)).adjoint = inj := by
  rw [← inj_adjoint,ContinuousLinearMap.adjoint_adjoint]

theorem inj_norm_le : ‖inj (ι:=ι)‖≤1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  change ‖includeBlock (B:=Option Bool) none v‖≤1*‖v‖
  rw [includeBlock_norm,one_mul]

theorem proj_norm_le : ‖proj (ι:=ι)‖≤1 := by
  rw [← inj_adjoint]
  simpa only [LinearIsometryEquiv.norm_map] using (inj_norm_le (ι:=ι))

def padGain (g : V ι→L[ℝ]X (ι:=ι)) : X (ι:=ι)→L[ℝ]X (ι:=ι) :=
  g.comp proj

def padRead (B : X (ι:=ι)→L[ℝ]V ι) : X (ι:=ι)→L[ℝ]X (ι:=ι) :=
  inj.comp B

def padPhysical (H : V ι→L[ℝ]V ι) : X (ι:=ι)→L[ℝ]X (ι:=ι) :=
  inj.comp (H.comp proj)

theorem padGain_read (g : V ι→L[ℝ]X (ι:=ι)) (B : X (ι:=ι)→L[ℝ]V ι) :
    (padGain g).comp (padRead B)=g.comp B := by
  ext1 x
  simp [padGain,padRead,ContinuousLinearMap.comp_apply,inj,proj]

theorem pad_gain_adjoint (g : V ι→L[ℝ]X (ι:=ι)) :
    (padGain g).adjoint=inj.comp g.adjoint := by
  rw [padGain,adjoint_comp,proj_adjoint]

theorem pad_skew (h g : V ι→L[ℝ]X (ι:=ι)) (H : V ι→L[ℝ]V ι) :
    skew (padGain h) (padGain g) (padPhysical H)=skew h g H := by
  unfold skew
  rw [pad_gain_adjoint,pad_gain_adjoint]
  ext1 x
  simp [padGain,padPhysical,ContinuousLinearMap.comp_apply,inj,proj]

theorem pad_prefix {μ : Measure ℝ} (r : ℝ) (g : ℝ→V ι→L[ℝ]X (ι:=ι))
    (B : ℝ→X (ι:=ι)→L[ℝ]V ι) (s : ℝ) :
    prefixOperator μ r (fun t=>padGain (g t)) (fun t=>padRead (B t)) s =
      prefixOperator μ r g B s := by
  simp only [prefixOperator,padGain_read]

theorem pad_prefixInverse {μ : Measure ℝ} (r : ℝ) (g : ℝ→V ι→L[ℝ]X (ι:=ι))
    (B : ℝ→X (ι:=ι)→L[ℝ]V ι) (s : ℝ) :
    prefixInverse μ r (fun t=>padGain (g t)) (fun t=>padRead (B t)) s =
      prefixInverse μ r g B s := by
  rw [prefixInverse,pad_prefix,prefixInverse]

/-- Equality of the padded and source coefficients, including the
rectangular gain adjoint and the signed integral, at every input. -/
theorem pad_coefficient {μ : Measure ℝ} (r : ℝ) (e h : V ι→L[ℝ]X (ι:=ι))
    (g : ℝ→V ι→L[ℝ]X (ι:=ι)) (B : ℝ→X (ι:=ι)→L[ℝ]V ι)
    (H : ℝ→V ι→L[ℝ]V ι) :
    coefficient μ r (padGain e) (padGain h) (fun t=>padGain (g t))
      (fun t=>padRead (B t)) (fun t=>padPhysical (H t)) =
        coefficient μ r e h g B H := by
  simp only [coefficient,pad_prefixInverse,pad_skew,pad_gain_adjoint]
  congr 1

end
end ColdStartV13.V13GainCPadding
