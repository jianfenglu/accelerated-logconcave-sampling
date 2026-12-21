import ColdStartV13.V0808DirectT4OuterFaceRead
import ColdStartV13.V0808InitialHeldWeightedBridge
import ColdStartV13.V0808DirectT4ClockWindowH

/-! The actual squared augmented position operator applied to the native
spare mark is precisely the original weighted root mark on Γ. -/
namespace ColdStartV13.V0808DirectT4OuterWeightedRead
open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space lift)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (face)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen native_read)
open ColdStartV13.V0808InitialNativeMultiplier (multiplier linear_read)
open ColdStartV13.V0808InitialNativeSideHeat (potential)
open ColdStartV13.V0808InitialNativeAugmentedHessian (hNRoot)
open ColdStartV13.V0808DirectT4ClockFaceBills (Ew M N)
open ColdStartV13.V0808DirectT4OuterFaceRead (radius zOld)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open private retained_root read_root from ColdStartV13.V0808DirectT4OuterFaceRead
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "Op" => X→L[ℝ]X

private theorem roots_same (J : X→ℝ) (hJ : ContDiff ℝ 2 J) (T : X→Op) (x : X) :
    VisitPositionAugmentedHessian.hNRoot J hJ T x=hNRoot J hJ T x := rfl

private theorem heat_field_congr {J J' : X→ℝ} (h : J=J')
    (hJ : ContDiff ℝ 2 J) (hJ' : ContDiff ℝ 2 J') (T : X→Op) (x : X) :
    hNRoot J hJ T x=hNRoot J' hJ' T x := by
  subst J'
  rfl

private theorem face_position (D : Inputs d) (y : D.Ambient) :
    (face D.spare y).2.1=y.1 := rfl

theorem geometry (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) :
    ∃ e : X→X≃X, (∀ x z,e x z=B D.C.frame t x z) ∧
      (∀ y,E y=replaceRow D.rootMap (fun x z=>e x z) y) ∧
      (∀ y, M D E ht (face D.spare y).1 (face D.spare y).2.1 =
        let w := readBlock D.root y.2
        hNRoot (potential D.C t w) (V0808InitialNativeSideHeat.actual D.C ht w).1
          (multiplier e (sampleLength (1/16) D.g₁ D.g₂) w) y.1) := by
  obtain ⟨e,hB,hN⟩ := native_read D ht E he
  obtain ⟨e',_,_,_,hB',_,_,hI,hOn,_,_⟩ :=
    V0808InitialPositionSelectedChart.actual D.C ht D.root E he
  have heq : e'=e := funext fun x=>Equiv.ext fun z=>(hB' x z).trans (hB x z).symm
  subst e'
  refine ⟨e,hB,hOn,fun y=>?_⟩
  let a := (face D.spare y).1
  let w := readBlock D.root y.2
  let s := sampleLength (1/16) D.g₁ D.g₂
  have hJ : D.heatField t a=potential D.C t w := by
    funext x
    change -Real.log (ColdStartV13.HeatEquation.density D.reference (1-t^2)
      (x+t • D.rootMap.adjoint a))=potential D.C t w x
    rw [retained_root D y,read_root D]
    rfl
  have hM : N D E a=multiplier e s w := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    change chosen D E (x,a) v=multiplier e s w x v
    rw [linear_read e hI s x w v,hN (x,a),retained_root D y,read_root D]
    rfl
  change VisitPositionAugmentedHessian.hNRoot (D.heatField t a)
    (V0808DirectT4ClockFaceBills.heat_C2 D ht a) (N D E a) (face D.spare y).2.1=_
  rw [roots_same,face_position D y,hM]
  exact heat_field_congr hJ (V0808DirectT4ClockFaceBills.heat_C2 D ht a)
    (V0808InitialNativeSideHeat.actual D.C ht w).1 (multiplier e s w) y.1

theorem weighted_point (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rp : D.Factor E p) (y : D.Ambient) :
    ENNReal.ofReal (Ew D E ht p (face D.spare y))≤
      V0808InitialHEBWeightedRay.cost D.C t
        ((E.symm y).1,(readBlock D.root (E.symm y).2,zOld D E p y)) := by
  obtain ⟨e,hB,hOn,hM⟩ := geometry D ht E he
  have hs := VisitGaussianDirection.sampleLength_small D.g₁ D.g₂
  have hW := V0808InitialHeldWeightedBridge.actual D.C ht D.root E e hB hOn
    hs (V0808DirectT4OuterFaceRead.radius_mem D hp) (zOld D E p) y
  change ENNReal.ofReal (‖M D E ht (face D.spare y).1 (face D.spare y).2.1
    (V0808DirectT4ClockHighSpare.field D E t p y)‖^2)≤_
  rw [V0808DirectT4OuterFaceRead.spare D hξ hpaths ht hp E he rp y,hM y]
  exact hW

end
end ColdStartV13.V0808DirectT4OuterWeightedRead

#assert_standard_axioms ColdStartV13.V0808DirectT4OuterWeightedRead.geometry
#assert_standard_axioms ColdStartV13.V0808DirectT4OuterWeightedRead.weighted_point
