import ColdStartV13.V0806ObservedNativeArrayDiff
import ColdStartV13.VisitStackAuxiliaryFixedLengthLikelihood
import ColdStartV13.VisitCoefficientNativeOmegaTonelli

namespace ColdStartV13.V0806ObservedNativePath
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackFullSourceLaw (fitted observedLog)
open ColdStartV13.VisitStackOriginalWeightedScore (dx dA)
open ColdStartV13.VisitNativeChronologicalBridge (assignedRadius assignedRadius_pos)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (survival_support)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.V0806ObservedNativeArrayDiff (inputPosition)
open scoped ENNReal ContDiff
noncomputable section
variable {d n rows grid H h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "A" => ArraySpace (M grid h) d

/-- A single original-source, finite-precision charge for the two physical relative score differences. -/
def rawCharge (μ : Measure X) (R : Radii n) (P : Program X n) (ρ : ℝ)
    (r : Slots (M grid h) n) (hr : r.rows.Nodup) (e : Tape X n≃Tape X n)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (β : ℝ) (c : Fin (M grid h)→ℝ) (k : Joint X→ℝ) : ℝ≥0∞ :=
  let E := fitted r hr e
  let D := scale (d:=d) (assignedRadius r R) (fun i=>(assignedRadius_pos r R i).ne')
  let C := fun j=>β*c j
  let J := fun (x : X) (y : A)=>
    let ν := fderiv ℝ (observedLog μ P ρ r hr e (raw k c)) (E (x,y))
    let u := inputPosition μ c k x y
    let Z := z (Λ.condKernel x) β (normalizedRead β C y)
    ENNReal.ofReal (‖dx ν-u‖^2+‖D.symm (dA ν-lift C Z)‖^2)
  ∫⁻x,(∫⁻y,J x y ∂(sourceRetainedJoint (Λ.condKernel x) (lift c) β).fst) ∂Λ.fst

/-- Works for every already selected physical likelihood family. In particular
it accepts the unaltered witness furnished alongside the `W` estimate. -/
theorem on_family (step : ℕ) (priceLength : ℝ) (hg : 1≤grid) (height : H=h+1)
    (μ : Measure X) [IsProbabilityMeasure μ] (R : Radii n) (P : Program X n) (ρ : ℝ)
    (r : Slots (M grid h) n) (hr : r.rows.Nodup) (e : Tape X n≃Tape X n)
    (hE : Measurable (fitted r hr e)) (hI : Measurable (fitted r hr e).symm)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (k : ℝ→Joint X→ℝ)
    (hk : ∀p,10≤p → ContDiff ℝ 2 (k p) ∧ (∀v,0<k p v) ∧
      (VisitObservedPhaseWhite.momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=RelativeDeBruijn.densityLaw (stdGaussian (Joint X)) (k p)) :
    ∀ζ : Reduction grid H,
    let c := column (height ▸ ζ : Reduction grid (h+1))
    let lhs := fun s p=> ∫⁻w,V0806ObservedPhysicalScores.cost μ R P ρ r hr e (raw (k p) (c s p)) w
      ∂observed Λ ζ s p height (fitted r hr e)
    let rhs := fun s p=>rawCharge μ R P ρ r hr e Λ (precisionGain p) (c s p) (k p)
    (∀{s p : ℝ},s∈Icc (0:ℝ) (1/16) → 10≤p → lhs s p=rhs s p) ∧
    (∫⁻s,∫⁻p,lhs s (max 10 p) ∂bracketMeasure priceLength ∂survivalMeasure d step)=
      ∫⁻s,∫⁻p,rhs s (max 10 p) ∂bracketMeasure priceLength ∂survivalMeasure d step := by
  intro ζ c lhs rhs
  have ident {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) : lhs s p=rhs s p := by
    obtain ⟨hK,hPos,hLaw⟩ := hk p hp
    exact V0806ObservedNativeArrayDiff.integrated hg height μ R P ρ r hr e hE hI Λ ζ hs hp (k p) hK hPos hLaw
  refine ⟨fun hs hp=>ident hs hp,lintegral_congr_ae ?_⟩
  filter_upwards [survival_support d step] with s hs
  exact lintegral_congr (fun p=>ident hs (le_max_left (10:ℝ) p))

/-- One likelihood for the entire realized comparison history, selected
before *any* reduction. Equality holds both on each valid `(s,p)` and on
the original nested precision/survival integral, not only Ω-almost surely. -/
theorem actual (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) (hg : 1≤grid) (height : H=h+1)
    (μ : Measure X) [IsProbabilityMeasure μ] (R : Radii n) (P : Program X n) (ρ : ℝ)
    (r : Slots (M grid h) n) (hr : r.rows.Nodup) (e : Tape X n≃Tape X n)
    (hE : Measurable (fitted r hr e)) (hI : Measurable (fitted r hr e).symm) :
    let Λ := phaseLaw F depth ξ history (step+1)
    let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (step+1)).1
    ∃ k : ℝ→Joint X→ℝ,
    (∀p,10≤p → ContDiff ℝ 2 (k p) ∧ (∀v,0<k p v) ∧
      (VisitObservedPhaseWhite.momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=RelativeDeBruijn.densityLaw (stdGaussian (Joint X)) (k p)) ∧
    ∀ζ : Reduction grid H,
    let c := column (height ▸ ζ : Reduction grid (h+1))
    let lhs := fun s p=> ∫⁻w,V0806ObservedPhysicalScores.cost μ R P ρ r hr e (raw (k p) (c s p)) w
      ∂observed Λ ζ s p height (fitted r hr e)
    let rhs := fun s p=>rawCharge μ R P ρ r hr e Λ (precisionGain p) (c s p) (k p)
    (∀{s p : ℝ},s∈Icc (0:ℝ) (1/16) → 10≤p → lhs s p=rhs s p) ∧
    (∫⁻s,∫⁻p,lhs s (max 10 p) ∂bracketMeasure L ∂survivalMeasure d step)=
      ∫⁻s,∫⁻p,rhs s (max 10 p) ∂bracketMeasure L ∂survivalMeasure d step := by
  intro Λ hΛ
  obtain ⟨k,hk⟩ := VisitStackAuxiliaryFixedLengthLikelihood.actual F depth hξ history step
  refine ⟨k,hk,?_⟩
  exact on_family step L hg height μ R P ρ r hr e hE hI Λ k hk

end
end ColdStartV13.V0806ObservedNativePath
#assert_standard_axioms ColdStartV13.V0806ObservedNativePath.actual
#print axioms ColdStartV13.V0806ObservedNativePath.actual

#assert_standard_axioms ColdStartV13.V0806ObservedNativePath.on_family
#print axioms ColdStartV13.V0806ObservedNativePath.on_family
