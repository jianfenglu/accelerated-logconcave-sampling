import ColdStartV13.VisitImpulseNativeDeltaFibre
import ColdStartV13.VisitImpulseLocalRawMoments

namespace ColdStartV13.VisitImpulseNativeLogScoreL2
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientScoreMotion
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitImpulseNativeNonzeroAdjoint
open scoped RealInnerProductSpace
noncomputable section
variable {d p H : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (Total p H+1) d
local notation "B" => X×X

/-- The ordinary raw Gibbs score, and every exact physical input
covector needed by the local entropy test, are in L² on the original
law as soon as the original conditional Gaussian KL is finite.
No fourth-moment or density-growth assumption is used. -/
theorem actual (μ : Measure X) [IsProbabilityMeasure μ]
    (hKL : klDiv μ (stdGaussian X)≠⊤) (hp₀ : 1≤p) (ζ : Reduction p H)
    {s w : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hw : 10≤w) :
    let β := gain w
    let e := full β (retained p H ζ s)
    let L := (sourceRetainedJoint μ (axis β e) β).fst
    MemLp (fderiv ℝ (arrayV μ β e)) 2 L ∧
      ∀ j : Fin (size p H),MemLp (pA μ β e j) 2 L := by
  intro β e L
  obtain ⟨hb,hb₂,hb₁⟩ := physical_gain hw
  have hh : 1/2≤(gain w)^2 := by
    rw [hb₂,le_div_iff₀ (by linarith : 0<1+w)]
    linarith
  have he : (∑ k,e k^2)=β^2 := (initial_path hp₀ ζ hs hh).1
  let S := fun y : A=>z μ β (normalizedRead β e y)
  have hY : MemLp (id : A→A) 2 L := VisitImpulseLocalRawMoments.array_second μ β e hKL
  have hS : MemLp S 2 L := VisitImpulseLocalRawMoments.score_second μ hb hb₁ e he hKL
  have hT : MemLp (fun y=>lift e (S y)) 2 L := (lift e).comp_memLp' hS
  let I : A→L[ℝ](A→L[ℝ]ℝ) := innerSL ℝ
  constructor
  · have hE : fderiv ℝ (arrayV μ β e)=fun y=>I (y-lift e (S y)) := by
      funext y
      apply ContinuousLinearMap.ext
      intro v
      rw [score_direction μ hb₁ e]
      change inner ℝ y v-inner ℝ (S y) ((lift e).adjoint v)=inner ℝ (y-lift e (S y)) v
      rw [inner_sub_left,(lift e).adjoint_inner_right]
    rw [hE]
    exact I.comp_memLp' (hY.sub hT)
  · intro j
    let R : (A→L[ℝ]ℝ)→L[ℝ](B→L[ℝ]ℝ) :=
      (ContinuousLinearMap.compL ℝ B A ℝ).flip (putPair j)
    change MemLp (fun y=>R (I (lift e (S y)))) 2 L
    exact R.comp_memLp' (I.comp_memLp' hT)

end
end ColdStartV13.VisitImpulseNativeLogScoreL2
#print axioms ColdStartV13.VisitImpulseNativeLogScoreL2.actual
