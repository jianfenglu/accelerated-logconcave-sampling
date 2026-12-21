import ColdStartV13.VisitInitialEntropyFibreProduct

namespace ColdStartV13.VisitInitialEntropyOriginalFibre
open Set Finset MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitImpulseTreeRestriction ColdStartV13.VisitImpulseCompactPhysicalCoeff
open ColdStartV13.VisitImpulseCompactObservedTest ColdStartV13.VisitImpulseCompactObservedRaw
open ColdStartV13.VisitImpulseCompactStaticSource
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitInitialEntropyLagPrice
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitCoefficientInitialPiolaLift
open ColdStartV13.VisitFreshPhysicalSplit ColdStartV13.VisitFreshOutputEnergy
open ColdStartV13.VisitInitialEntropyCompactLag ColdStartV13.VisitInitialEntropyCompactColumn
open ColdStartV13.VisitInitialEntropyRelabel
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitCoefficientInitialNativeLag ColdStartV13.VisitInitialLagMarkedEnergy
open scoped ENNReal
noncomputable section

variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

def slotProduct (C : Data d) (t : ℝ) (x : X) (s : ℝ) (θ : X→X≃ᵐX) (z₀ zβ : X) : ℝ≥0∞ :=
  let ψ := fun w : X×X=>θ w.1 w.2
  let A := fun i : Fin d=>
    let v := split (basisDir (true,i))
    ((fderiv ℝ (logChart C t θ) (x,z₀)).comp (liftMap ψ (x,z₀))) v+
      s * inner ℝ zβ ((liftMap ψ (x,z₀) v).2-v.2)
  ENNReal.ofReal |∑ i : Fin d,A i*(mark C.frame t x z₀ .delta) i|

/-- Complete same-law marked product at fixed physical X in the
original finite-p raw coordinates. This is an exact integral identity,
not an inequality imposed on a conditional side. -/
theorem actual (C : Data d) (hH : h+1=C.H) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (x : X) (time : ℕ)
    (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w) (θ : X→X≃ᵐX) (hθ : Matches C t θ) :
    let μ := Λ.condKernel x
    let ζ : Reduction C.p C.H := fun _=>⟨1,by simp⟩
    let n := (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length
    let β := precisionGain w
    let a := paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂
    let b := observedColumn (spareCompletion a) (Fin.last n) β
    let s := sampleLength (1/16) g₁ g₂
    absProduct C t Λ ζ s x w=
      ∫⁻ y,slotProduct C t x s θ (readBlock 0 y) (z μ β ((lift b).adjoint y))
        ∂(sourceRetainedJoint μ (lift b) β).fst := by
  intro μ ζ n β a b s
  let K := select (p:=C.p) (h:=h)
  let e := full β (retained C.p (h+1) (ones (p:=C.p) (h:=h)) s)
  let j := slot (p:=C.p) (h:=h) none
  let eqn := paddedRows_length C.p (h+1) (Wn C.p h) g₁ g₂
  let T := compactProduct C t μ x β s (e ∘ K) j θ
  let j₀ := Fin.last n
  let a₀ := spareGain (spareCompletion a) j₀ β
  let raw := fun u : (X×X)×(Realization d×X)=>
    attenuateSample (lift (spareCompletion a)) (lift (basis j₀)) a₀ (√(1-a₀^2)) u.1.1
      (taggedArray (actualMixedTags (h+1) time g₁ g₂ (paths C.p h)) u.2.1,u.2.2)
  let ρ := (((μ.prod (Measure.dirac x)).prod ((baseMeasure d).prod (stdGaussian X))).map raw)
  let ρ₁ := (sourceRetainedJoint μ (lift b) β).fst
  have hLaw : ρ=ρ₁ := by
    have hh := actual_conditioned μ x (h+1) (Wn C.p h) time C.p1 g₁ g₂ (paths C.p h)
      (paths_inj C.p h) (fun _=>1) (fun _=>by norm_num) (fun _=>by norm_num) hw
    have he : VisitReducedArrayGainGeometry.reduced a (fun _=>1)=a := by
      funext i
      change (1:ℝ)*a i=a i
      exact one_mul _
    dsimp only at hh
    rw [show VisitReducedArrayGainGeometry.reduced
      (paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂) (fun _=>1)=a from he] at hh
    exact hh
  have hβ : β^2<1 := (VisitCoefficientActiveBudget.physical_gain hw).2.2
  have hT : Measurable T := (continuous_product C ht μ x hβ s (e ∘ K) j θ hθ).measurable
  have hCompact := VisitInitialEntropyFibreProduct.actual C hH ht Λ x time g₁ g₂ hw θ hθ
  dsimp only at hCompact
  change absProduct C t Λ ζ s x w=∫⁻ y,T y ∂ρ.map (castArray (congrArg (·+1) eqn)) at hCompact
  rw [hCompact,lintegral_map hT (cast_measurable (congrArg (·+1) eqn)),hLaw]
  apply lintegral_congr
  intro y
  have hroot : readBlock j (castArray (congrArg (·+1) eqn) y)=readBlock 0 y :=
    cast_root eqn y
  have hnorm := normalized_actual (d:=d) (h:=h) C.p1 g₁ g₂ hw y
  change normalizedRead β (e ∘ K) (castArray (congrArg (·+1) eqn) y)=(lift b).adjoint y at hnorm
  simp only [T,compactProduct,slotProduct,hroot,hnorm]

#print axioms actual
end
end ColdStartV13.VisitInitialEntropyOriginalFibre
