import ColdStartV13.VisitInitialEntropyRelabel
import ColdStartV13.VisitInitialEntropyCompactLag
import ColdStartV13.VisitInitialEntropyCompactColumn
import ColdStartV13.VisitImpulseCompactObservedTest

namespace ColdStartV13.VisitInitialEntropyFibreProduct
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitImpulseTreeRestriction ColdStartV13.VisitImpulseCompactPhysicalCoeff
open ColdStartV13.VisitImpulseCompactObservedTest ColdStartV13.VisitImpulseCompactObservedRaw
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitInitialEntropyLagPrice
open ColdStartV13.VisitInitialEntropyRelabel ColdStartV13.VisitInitialEntropyCompactLag
open ColdStartV13.VisitInitialEntropyCompactColumn
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitCoefficientInitialNativeLag
open scoped ENNReal
noncomputable section

variable {d h : ℕ}
local notation "X" => Space d

/-- Exact original finite-p fibre test. Height casts only represent
that the root data have valid height h+1; they preserve the full
conditional law, root block, and genuinely nonzero spare score. -/
theorem actual (C : Data d) (hH : h+1=C.H) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (x : X) (time : ℕ)
    (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w) (θ : X→X≃ᵐX) (hθ : Matches C t θ) :
    let μ := Λ.condKernel x
    let ζ : Reduction C.p C.H := fun _=>⟨1,by simp⟩
    let β := precisionGain w
    let s := sampleLength (1/16) g₁ g₂
    let K := select (p:=C.p) (h:=h)
    let e := full β (retained C.p (h+1) (ones (p:=C.p) (h:=h)) s)
    let T := compactProduct C t μ x β s (e ∘ K) (slot (p:=C.p) (h:=h) none) θ
    absProduct C t Λ ζ s x w=
      ∫⁻ b,T b ∂nativeRawLaw (p:=C.p) (h:=h) μ x time g₁ g₂ w := by
  intro μ ζ β s K e T
  let ec := full β (retained C.p C.H ζ s)
  let Hc := congrArg (fun H=>Total C.p H+1) hH
  let I := K.trans (relabel Hc)
  let j := slot (p:=C.p) (h:=h) none
  let ρ := (sourceRetainedJoint μ (axis (d:=d) β ec) β).fst
  let ρ₀ := (sourceRetainedJoint μ (axis (d:=d) β e) β).fst
  have hCol : ec ∘ I=e ∘ K := by
    have hh := cast_coeff (p:=C.p) hH β s
    dsimp only at hh
    funext i
    have hi := congrFun hh (I i)
    change e ((I i).cast Hc.symm)=ec (I i) at hi
    have heq : (I i).cast Hc.symm=K i := Fin.ext rfl
    rw [heq] at hi
    exact hi.symm
  have hRoot : ec ((0:Fin (Total C.p C.H)).castSucc)=s :=
    length_root C.H ζ β s
  have hh : absProduct C t Λ ζ s x w=∫⁻ b,T b ∂ρ.map (keep I) := by
    have h := VisitInitialEntropyCompactLag.test C ht Λ x ζ s hw I j (root_cast hH)
      (support_cast hH β s) θ hθ
    dsimp only at h
    change absProduct C t Λ ζ s x w=
      ∫⁻ b,compactProduct C t μ x β (ec ((0:Fin (Total C.p C.H)).castSucc)) (ec ∘ I) j θ b
        ∂ρ.map (keep I) at h
    rw [hRoot,hCol] at h
    exact h
  have hβ : β^2<1 := (VisitCoefficientActiveBudget.physical_gain hw).2.2
  have hT : Measurable T :=
    (continuous_product C ht μ x hβ s (e ∘ K) j θ hθ).measurable
  have hCast : ρ.map (castArray Hc.symm)=ρ₀ := cast_law (p:=C.p) hH.symm μ β s
  calc
    _ = ∫⁻ b,T b ∂ρ.map (keep I) := hh
    _ = ∫⁻ y,T (keep I y) ∂ρ := lintegral_map hT (keep I).continuous.measurable
    _ = ∫⁻ y,T (keep K y) ∂ρ.map (castArray Hc.symm) := test_cast Hc K ρ T hT
    _ = ∫⁻ y,T (keep K y) ∂ρ₀ := by rw [hCast]
    _ = _ := (VisitImpulseCompactObservedTest.test (h:=h) C.p1 μ x time g₁ g₂ hw T
      hT.aemeasurable).symm

#print axioms actual
end
end ColdStartV13.VisitInitialEntropyFibreProduct
