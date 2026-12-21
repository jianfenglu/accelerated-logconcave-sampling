import ColdStartV13.VisitActualSpareDisintegration
import ColdStartV13.VisitNativeFibreScore
namespace ColdStartV13.VisitActualShiftedScoreProjection
open Set Filter WithLp MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitActualSpareDisintegration ColdStartV13.VisitNativeFibreScore
open ColdStartV13.VisitRetainedGaussianSplit ColdStartV13.VisitActualRetainedSource
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitActualAngularMixed ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitActualMovingGainLikelihood
open ColdStartV13.VisitController ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitSourceSpareScoreProjection
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitMomentumClock ColdStartV13.OUIntegratedMark
open ColdStartV13.VisitSparePhysical ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1700000

/-- The exact actual score, tested in every retained-measurable spatial
direction, is the OU projection from high to low precision with the
manuscript's 1/β normalization. The prior disintegration and literal
retained law are shared across both precision rows. -/
theorem actual {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀ i,0≤ζ i) (hζ₁ : ∀ i,ζ i≤1)
    (C : State d ((paddedRows grid H nw g₁ g₂).length+1)≃State d ((paddedRows grid H nw g₁ g₂).length+1))
    (hC : Continuous C) (hI : Continuous C.symm)
    (hs : ∀ x,peek (Fin.last _) (C x)=peek (Fin.last _) x)
    (ht : ∀ x u,C (x+atom (Fin.last _) u)=C x+atom (Fin.last _) u) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let c := ∑i,(η i)^2
    let j := Fin.last n
    let b := fun p=>observedColumn (spareCompletion η) j (precisionGain p)
    let m := contraction η ∘ C.symm
    let Γ := (stdGaussian (Space d)).prod (stdGaussian (ArraySpace (n+1) d))
    ∃ ν : Measure (State d (n+1)), ∃ K : Kernel (State d (n+1)) (Space d),
      ∃ k : ℝ→Joint (Space d)→ℝ,
      IsProbabilityMeasure ν ∧ IsMarkovKernel K ∧
      (∀ {p : ℝ}, 10≤p → ContDiff ℝ 2 (k p) ∧ (∀ x,0<k p x) ∧
        rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p=densityLaw Γ (inputLikelihood (k p) (b p)) ∧
        ((rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p).map C).map (split j) =
          ν ⊗ₘ sourceSpareKernel K (fun _=>c) m p) ∧
      ∀ {p v : ℝ}, 10≤p → p<v → ∀ᵐ R ∂ν, ∀ y u : Space d,
        ⟪Z (k p) (b p) C (filled j (R,y)),u⟫_ℝ/precisionGain p =
          ouMark (sourceSpareKernel K (fun _=>c) m v R)
            (fun w=>⟪Z (k v) (b v) C (filled j (R,w)),u⟫_ℝ/precisionGain v) (ouPrecisionClock c v p) y := by
  intro n η c j b m Γ
  obtain ⟨ν,K,hν,hK,hJ,hproj⟩ := VisitActualSpareDisintegration.actual F depth ξ history jstep H nw time hg
    g₁ g₂ paths ζ hζ₀ hζ₁ C hC hI hs ht
  let : IsProbabilityMeasure ν := hν
  let : IsMarkovKernel K := hK
  have hη : ∑i,(η i)^2≤1/128 := (reduced_mass _ ζ hζ₀ hζ₁).trans (paddedCoeff_mass grid H nw hg g₁ g₂)
  have hE (p : ℝ) (hp : 10≤p) : ∃ k : Joint (Space d)→ℝ,
      ContDiff ℝ 2 k ∧ (∀ x,0<k x) ∧
        rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p=densityLaw Γ (inputLikelihood k (b p)) := by
    obtain ⟨k,hk,hpos,_,hraw⟩ := actual_uniform_gain_likelihood (grid:=grid) F depth hξ history jstep hp
    exact ⟨k,hk,hpos,hraw H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁⟩
  let k : ℝ→Joint (Space d)→ℝ := fun p=>if hp : 10≤p then Classical.choose (hE p hp) else fun _=>1
  have hk (p : ℝ) (hp : 10≤p) : ContDiff ℝ 2 (k p) ∧ (∀ x,0<k p x) ∧
      rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p=densityLaw Γ (inputLikelihood (k p) (b p)) := by
    dsimp only [k]
    rw [dite_eq_left hp]
    exact Classical.choose_spec (hE p hp)
  refine ⟨ν,K,k,hν,hK,?_,?_⟩
  · intro p hp
    exact ⟨(hk p hp).1,(hk p hp).2.1,(hk p hp).2.2,hJ hp⟩
  · intro p v hp hpv
    have hv := hp.trans hpv.le
    have hM (s : ℝ) (h : 10≤s) :=
      matched η hη h (k s) (hk s h).1 (hk s h).2.1 C hC hI hs ht ν K
        (by rw [←(hk s h).2.2]; exact hJ h)
    filter_upwards [hM p hp,hM v hv] with R hpR hvR
    intro y u
    rw [hpR]
    convert hproj hp hpv R y u using 2
    funext w
    exact hvR w u
end
end ColdStartV13.VisitActualShiftedScoreProjection
#print axioms ColdStartV13.VisitActualShiftedScoreProjection.actual
