import ColdStartV13.VisitActualUniformGainLikelihood
import ColdStartV13.VisitRawFullDensity
import ColdStartV13.VisitFullArrayThirdChart
import Mathlib.MeasureTheory.Group.Measure
namespace ColdStartV13.VisitNativeAncestralDensity
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitObservedPhaseDensityEnvelope
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitGaussianArrayLikelihood ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitActualMixedArrayDensity
open scoped ENNReal


open ColdStartV13.VisitActualMovingGainLikelihood ColdStartV13.VisitRawFullDensity
noncomputable section
set_option maxHeartbeats 1300000
/-- The original mixed physical/auxiliary/spare scalar/spatial array law in its
native (X,A) coordinates. The second source coordinates are not assumed Gaussian
after conditioning on the previous refreshed kinetic state. -/
def rawLaw {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ → ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw → List (Edge grid)) (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ) (p : ℝ) :
    Measure (Space d × ArraySpace ((paddedRows grid H nw g₁ g₂).length+1) d) :=
  let ρ := (phaseLaw F depth ξ history (jstep+1)).map (Prod.swap : Space d×Space d → Space d×Space d)
  let n := (paddedRows grid H nw g₁ g₂).length
  let tags := actualMixedTags H time g₁ g₂ paths
  let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
  let e := spareCompletion η
  let β := precisionGain p
  let j := Fin.last n
  let a := spareGain e j β
  let Q₁ := lift (d:=d) e
  let G := stdGaussian (Space d)
  (ρ.prod ((baseMeasure d).prod G)).map (fun z : (Space d×Space d)×(Realization d×Space d) =>
    (z.1.2,attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) z.1.1
      (taggedArray tags z.2.1,z.2.2)))
abbrev State (d m : ℕ) := Space d × ArraySpace m d
def vol (d m : ℕ) : Measure (State d m) := (volume : Measure (Space d)).prod (volume : Measure (ArraySpace m d))
def reindex {d n m : ℕ} (h : n=m) (μ : Measure (State d n)) : Measure (State d m) := h ▸ μ

/-- Input to the true triangular chart is an explicit positive C² density
in the original native array (not a self-assumed density of the observation). -/
theorem actual_native_raw_density {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ)
    {ξ : ℝ} (hξ : 0 < ξ) (history : ℕ → ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1 ≤ grid)
    (g₁ g₂ : ℝ) (paths : Fin nw → List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ)
    (hζ₀ : ∀ i, 0 ≤ ζ i) (hζ₁ : ∀ i, ζ i ≤ 1) {p : ℝ} (hp : 10 ≤ p) :
    let m := (paddedRows grid H nw g₁ g₂).length+1
    ∃ f : State d m → ℝ, rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p = densityLaw (vol d m) f ∧
      ContDiff ℝ 2 f ∧ ∀ y, 0 < f y := by
  intro m
  obtain ⟨k,hk,hkpos,_,hgain⟩ := actual_uniform_gain_likelihood (grid:=grid) F depth hξ history jstep hp
  let n := (paddedRows grid H nw g₁ g₂).length
  let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
  let Q := lift (d:=d) (observedColumn (spareCompletion η) (Fin.last n) (precisionGain p))
  let Lr : State d m →L[ℝ] Joint (Space d) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ _ _).prod (Q.adjoint.comp (ContinuousLinearMap.snd ℝ _ _)))
  let h := fun z : State d m => k (Lr z)
  have hR : rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p =
      densityLaw ((stdGaussian (Space d)).prod (stdGaussian (ArraySpace m d))) h :=
    hgain H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁
  obtain ⟨hD,hs,hp'⟩ := fixed_ambient_density h (hk.comp Lr.contDiff) (fun z => hkpos _)
  exact ⟨_,hR.trans hD,hs,hp'⟩

theorem observed_density {d n m : ℕ} (hh : n=m) (μ : Measure (State d n))
    (hμ : ∃ f, μ = densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧ ∀ y, 0 < f y)
    (c : State d m ≃ State d m) (hc : ContDiff ℝ 3 c) (hi : ContDiff ℝ 3 c.symm) :
    ∃ f : State d m → ℝ, reindex hh μ = densityLaw (vol d m) f ∧
      let g := fun y => |(fderiv ℝ c.symm y).det| * f (c.symm y)
      (reindex hh μ).map c = densityLaw (vol d m) g ∧ ContDiff ℝ 2 g ∧ (∀ y, 0 < g y) ∧
        ContDiff ℝ 1 (fderiv ℝ (Real.log ∘ g)) ∧ ∀ y, IsSymmSndFDerivAt ℝ (Real.log ∘ g) y := by
  subst m
  obtain ⟨f,hf,hs,hp⟩ := hμ
  let : (vol d n).IsAddHaarMeasure := by unfold vol; infer_instance
  have hh' := positive_C2_density_of_chart (vol d n) c hc hi f hs hp
  refine ⟨f,hf,?_⟩
  rw [show reindex rfl μ = densityLaw (vol d n) f from hf]
  have hl := hh'.2.1.log (fun z => (hh'.2.2 z).ne')
  exact ⟨hh'.1,hh'.2.1,hh'.2.2,hl.fderiv_right (m:=1) (by norm_num),fun y => hl.contDiffAt.isSymmSndFDerivAt (by simp)⟩
end
end ColdStartV13.VisitNativeAncestralDensity
#print axioms ColdStartV13.VisitNativeAncestralDensity.actual_native_raw_density
#print axioms ColdStartV13.VisitNativeAncestralDensity.observed_density
