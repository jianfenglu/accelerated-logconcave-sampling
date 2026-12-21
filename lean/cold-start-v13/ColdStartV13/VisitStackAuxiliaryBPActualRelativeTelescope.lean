import ColdStartV13.VisitStackAuxiliaryBPNativeRelativeLog
import ColdStartV13.VisitStackAuxiliaryBPAmbientScoreCore
import ColdStartV13.VisitStackAuxiliaryBPShearDensity
import ColdStartV13.VisitChartContinuity

namespace ColdStartV13.VisitStackAuxiliaryBPActualRelativeTelescope
open Set MeasureTheory ProbabilityTheory Finset Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitFreshPullback
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient)
open ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio (heat heat_pos)
open ColdStartV13.VisitChartContinuity (obs)
open scoped BigOperators
noncomputable section
variable {p h d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "T" => State d (M p h)
local notation "S" => VisitTerminalAllNodeTape.B p h d

/-- Attach the exact positive native density to an actual preshear
relative log book. At the output the reference uses the original
terminal heat target at the literally sheared position. -/
theorem actual (μ : Measure X) [IsProbabilityMeasure μ]
    (J₀ J₁ : X→ℝ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (hJ₀ : ∀x,heat μ 1 x=Real.exp (-J₀ x))
    (hJ₁ : ∀x,heat μ (Real.sqrt (1-t^2)) x=Real.exp (-J₁ x))
    (E : S≃S) (f : T→ℝ) (hfC : ContDiff ℝ 2 f) (hf : ∀x,0<f x)
    (hC₀ : ContDiff ℝ 3 (native E)) (hI₀ : ContDiff ℝ 3 (native E).symm)
    (hC₁ : ContDiff ℝ 3 (native (E.trans (shearPack t))))
    (hI₁ : ContDiff ℝ 3 (native (E.trans (shearPack t))).symm)
    (θ₀ : X→X≃ᵐX) (θ : N p h→X→B≃ᵐB)
    (c : N p h→T→X) (r : N p h→ℝ) (hr : ∀i,0<r i)
    (hθ₀ : ∀a,Differentiable ℝ (θ₀ a))
    (hθ₀I : ∀a,Differentiable ℝ (θ₀ a).symm)
    (hθ : ∀i a,Differentiable ℝ (θ i a))
    (hθI : ∀i a,Differentiable ℝ (θ i a).symm) :
    let C₀ := native E
    let C₁ := native (E.trans (shearPack t))
    let R₀ := fun x : T=>peek (slot none) x
    let P := fun (i : N p h) (x : T)=>(peek (slot (some (.inl i))) x,peek (slot (some (.inr i))) x)
    (∀y,let x := C₀.symm y
      (shearAmbient t y).1=x.1+t • θ₀ x.1 (R₀ x)) →
    (∀y,let x := C₀.symm y
      Real.log (stdDensity x.2)-Real.log (stdDensity y.2)=
        (Real.log (gaussianPDF' (R₀ x))-Real.log (gaussianPDF' (θ₀ x.1 (R₀ x))))+
          ∑i,(Real.log (gaussianPairPDF (P i x))-
            Real.log (gaussianPairPDF (θ i (c i x) (P i x))))) →
    (∀y,let x := C₀.symm y
      |(fderiv ℝ C₀.symm y).det|=
        |(fderiv ℝ (θ₀ x.1).symm (θ₀ x.1 (R₀ x))).det| * 
          ∏i,|(fderiv ℝ (θ i (c i x)).symm (θ i (c i x) (P i x))).det|) →
    ∀y,
      let x := C₀.symm y
      let ℓ₀ := chartLog gaussianPDF'
        (fun z=>gaussianPDF' z*forceWeight μ x.1 1 t (Real.sqrt (1-t^2)) z)
        (θ₀ x.1) (fderiv ℝ (θ₀ x.1)) (R₀ x)
      let ℓ := fun i=>chartLog gaussianPairPDF
        (fun z=>gaussianPairPDF z*pairForceWeight μ (c i x) (r i) 0 0 z)
        (θ i (c i x)) (fderiv ℝ (θ i (c i x))) (P i x)
      VisitStackAuxiliaryBPAmbientScore.rel (obs C₁ f) J₁ (shearAmbient t y)-
        VisitStackAuxiliaryBPAmbientScore.rel f J₀ x=ℓ₀+∑i,ℓ i := by
  intro C₀ C₁ R₀ P hX hG hD y x ℓ₀ ℓ
  let y₁ := shearAmbient t y
  let D := |(fderiv ℝ C₀.symm y).det|
  have h := VisitStackAuxiliaryBPNativeRelativeLog.actual μ ht x.1 y₁.1 x.2 y.2 (θ₀ x.1)
    (R₀ x) (hθ₀ _ _) (hθ₀I _ _) (fun i=>c i x) r hr (fun i=>θ i (c i x))
    (fun i=>P i x) (fun i=>hθ i _ _) (fun i=>hθI i _ _) (f x) (hf x) D (hX y) (hG y) (hD y)
  change (Real.log (D*f x)-Real.log (heat μ (Real.sqrt (1-t^2)) y₁.1*stdDensity y.2))-
      (Real.log (f x)-Real.log (heat μ 1 x.1*stdDensity x.2))=ℓ₀+∑i,ℓ i at h
  rw [Real.log_mul (heat_pos μ
      (Real.sqrt_pos.mpr (by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])) _).ne'
      (stdDensity_pos _).ne',
    Real.log_mul (heat_pos μ (by norm_num : 0<(1:ℝ)) _).ne' (stdDensity_pos _).ne',
    hJ₀,hJ₁,Real.log_exp,Real.log_exp] at h
  have ho : obs C₁ f y₁=D*f x :=
    VisitStackAuxiliaryBPShearDensity.actual E t f hfC hf hC₀ hI₀ hC₁ hI₁ y
  change (Real.log (obs C₁ f y₁)+J₁ y₁.1-Real.log (stdDensity y.2))-
    (Real.log (f x)+J₀ x.1-Real.log (stdDensity x.2))=ℓ₀+∑i,ℓ i
  rw [ho]
  linarith only [h]

end
end ColdStartV13.VisitStackAuxiliaryBPActualRelativeTelescope
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualRelativeTelescope.actual
