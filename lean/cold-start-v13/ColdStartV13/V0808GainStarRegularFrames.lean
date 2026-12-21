import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainSameSideRegular
import ColdStartV13.V0808GainProjectedAffineMark
import ColdStartV13.V0808GainSideAnalytic
import ColdStartV13.V0808GainPairedSignedWindow

/-! Both actual angular frames share one erased side, one source
density, and one canonical spare kernel. Only the held affine marks
and the rectangular multiplier differ. -/
namespace ColdStartV13.V0808GainStarRegularFrames
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open GaussianSobolev (V)
open ClockScheduledHstarPrice (Data)
open VisitGeneralSideFrame (Frame Regular)
open VisitGeneralActualEasyRead (ProjectedMark)
open VisitGeneralGainClock (time)
open VisitFiniteGaussianProjection (TameRatio)
open VisitHardPolynomialInputs (C1Poly)
open VisitPositionMixedScore (posScore momScore)
open VisitMomentumRegression (absoluteGain)
open VisitRetainedLikelihoodBridge (relativeJointLog)
open VisitRetainedOUProjection (retainedLower)
open VisitComplementDensity (stdDensity)
open RelativeDeBruijn (densityLaw)
open V0808GainSameSideRegular (frame)
open V0808GainUpperSideThinLog (sidePotential)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainConditionalHaar.RowMass (rowMass)
open V0808GainConditionalHaar.NativeConditional (sideTotal)
open V0808PaidGainHessian (prior)
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n
local notation "Y" => X×X

def affine {K : Type*} [Fintype K]
    (U : X→X→L[ℝ]V K) (b : X→V K) (z : Y→X) : Y→V K :=
  fun y=>b y.1+U y.1 (z y)

/-- Exact analytic requirements of the *one* common lower likelihood,
not a second regularity or price requirement for each perturbation. -/
structure LogJets (J : X→ℝ) (U : ℝ→Y→ℝ) (a v : ℝ) : Prop where
  fixed : ∀p:ℝ,10≤p→ContDiff ℝ 4 (U p) ∧ C1Poly (fderiv ℝ (U p)) ∧
    ContDiff ℝ 2 (posScore (U p)) ∧ C1Poly (posScore (U p)) ∧
    ∃b>0,∃cap≥0,∀z:Y,Real.exp (-J z.1)*(stdDensity z.2*Real.exp (U p z))≤cap*Real.exp (-b*‖z‖^2)
  uniform : ∃k : ℕ,∃cap≥1,∀p∈Icc a v,ContDiff ℝ 3 (momScore (U p)) ∧
    ∀i≤3,∀z:Y,‖iteratedFDeriv ℝ i (momScore (U p)) z‖≤cap*(1+‖z‖)^k

/-- No circular use of a lower mixed price is needed for these mark
fields. The high L2 input refers to the geometric mark itself. -/
structure AffineMark {K : Type*} [Fintype K]
    (ν : Measure X) (κ : Kernel X X) (a : ℝ) (zHi : Y→X) (zLo : ℝ→Y→X)
    (U : X→X→L[ℝ]V K) (b : X→V K) : Prop where
  cont : Continuous U
  contOffset : Continuous b
  bound : ∃B : ℝ,∀x,‖U x‖≤B
  highMem : MemLp (affine U b zHi) 2 (ν ⊗ₘ κ)
  lowMeas : Measurable (Function.uncurry (fun p=>affine U b (zLo p)))
  lowSmooth : ∀p,ContDiff ℝ 2 (affine U b (zLo p))
  lowPoly : ∀p,C1Poly (affine U b (zLo p))
  lowUniform : ∃m : ℕ,∃Dφ≥0,∀p∈Icc a (a+1),∀z,
    ‖fderiv ℝ (affine U b (zLo p)) z‖≤Dφ*(1+‖z‖)^m

set_option maxHeartbeats 2600000 in
/-- Both fixed-side frames use the precise physical projected affine
marks, constructed by conditional expectation on the common spare;
the proof does not posit those two projected identities. -/
theorem fixed {K : Type*} [Fintype K] [DecidableEq K]
    (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128)
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (j : Fin n) (side : A) (f : S→ℝ) [IsMarkovKernel (canonicalSpare j f)] (hf : TameRatio f 1)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hν : ν=densityLaw volume (fun x=>rowMass j side f x/sideTotal j side f))
    (D : A→L[ℝ]X) (zHi : Y→X) (zLo : ℝ→Y→X)
    (U₁ : X→X→L[ℝ]X) (b₁ : X→X)
    (U₂ : X→X→L[ℝ]V K) (b₂ : X→V K)
    (N₂ : X→V K→L[ℝ]X) (m₂ : ContDiff ℝ 2 N₂) (p₂ : C1Poly N₂) (h₂ : ∀x,‖N₂ x‖≤1) :
    let J := sidePotential (prior C) (r^2) D side
    let jC := (V0808GainSideAnalytic.reference C hr hr₁ D side).1
    let R₁ := frame (K:=Fin d) c v j side f ν J (jC.of_le (by norm_num))
      (fun _=>ContinuousLinearMap.id ℝ X) (affine (K:=Fin d) U₁ b₁ zHi)
      (fun p=>affine (K:=Fin d) U₁ b₁ (zLo p))
    let R₂ := frame (K:=K) c v j side f ν J (jC.of_le (by norm_num))
      N₂ (affine U₂ b₂ zHi) (fun p=>affine U₂ b₂ (zLo p))
    let U := fun p=>Function.uncurry (relativeJointLog R₁.κ R₁.A (absoluteGain c p))
    ProjectedMark ν R₁.Hi a (time R₁.gain v) zHi zLo →
    LogJets J U a v →
    AffineMark (K:=Fin d) ν R₁.Hi a zHi zLo U₁ b₁ →
    AffineMark ν R₁.Hi a zHi zLo U₂ b₂ →
    Regular R₁ a v (1/8) (1/2) ∧ Regular R₂ a v (1/8) (1/2) ∧
      R₁.μ=R₂.μ ∧
      (∀p,R₁.lo v p=R₂.lo v p) ∧
      (∀p∈Icc a (a+1),
        retainedLower R₁.μ (time R₁.gain v p)=retainedLower R₂.μ (time R₂.gain v p)) := by
  intro J jC R₁ R₂ U hZ hJets hM₁ hM₂
  obtain ⟨_,jP,jDP,jInt,jPSD⟩ := V0808GainSideAnalytic.reference C hr hr₁ D side
  obtain ⟨B₁,hB₁⟩ := hM₁.bound
  obtain ⟨B₂,hB₂⟩ := hM₂.bound
  have hP₁ : ProjectedMark R₁.ν R₁.Hi a (time R₁.gain v) R₁.ψ R₁.φ :=
    V0808GainProjectedAffineMark.actual_of_uniform ν R₁.Hi a (time R₁.gain v) zHi zLo hZ
      U₁ b₁ hM₁.cont hM₁.contOffset B₁ hB₁ hM₁.highMem
  have hP₂ : ProjectedMark R₂.ν R₂.Hi a (time R₂.gain v) R₂.ψ R₂.φ :=
    V0808GainProjectedAffineMark.actual_of_uniform ν R₁.Hi a (time R₁.gain v) zHi zLo hZ
      U₂ b₂ hM₂.cont hM₂.contOffset B₂ hB₂ hM₂.highMem
  let I : X→X→L[ℝ]X := fun _=>ContinuousLinearMap.id ℝ X
  have hId : C1Poly I := by
    refine ⟨contDiff_const,⟨‖ContinuousLinearMap.id ℝ X‖,norm_nonneg _,0,?_⟩,⟨0,le_rfl,0,?_⟩⟩
    · intro x;simp [I]
    · intro x;simp [I]
  have hR₁ : Regular R₁ a v (1/8) (1/2) :=
    V0808GainSameSideRegular.fixed (K:=Fin d) hc hc' ha hv j side f hf ν hν J jC jP jDP
      jPSD jInt I contDiff_const hId (fun _=>ContinuousLinearMap.norm_id_le)
      (affine (K:=Fin d) U₁ b₁ zHi) (fun p=>affine (K:=Fin d) U₁ b₁ (zLo p))
      hM₁.lowMeas hM₁.lowSmooth
      hM₁.lowPoly hM₁.lowUniform hP₁ hJets.fixed hJets.uniform
  have hR₂ : Regular R₂ a v (1/8) (1/2) :=
    V0808GainSameSideRegular.fixed (K:=K) hc hc' ha hv j side f hf ν hν J jC jP jDP
      jPSD jInt N₂ m₂ p₂ h₂ (affine U₂ b₂ zHi) (fun p=>affine U₂ b₂ (zLo p))
      hM₂.lowMeas hM₂.lowSmooth
      hM₂.lowPoly hM₂.lowUniform hP₂ hJets.fixed hJets.uniform
  exact ⟨hR₁,hR₂,rfl,fun _=>rfl,fun _ _=>rfl⟩

end
end ColdStartV13.V0808GainStarRegularFrames
#assert_standard_axioms ColdStartV13.V0808GainStarRegularFrames.fixed
#print axioms ColdStartV13.V0808GainStarRegularFrames.fixed
