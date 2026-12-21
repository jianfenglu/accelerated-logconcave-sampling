import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHEBChosenPaid
import ColdStartV13.V0808InitialRawMomentumBudget
import ColdStartV13.VisitRetainedArrayBayes
import ColdStartV13.VisitCoefficientSourceBochner
import ColdStartV13.VisitCoefficientPhysicalPath
import ColdStartV13.VisitCoefficientReadJets

/-! Dock the first same-Γ hEB receiver to the literal root-only
coefficient-product measure. Only the three physical reads are
transported; padded and compact arrays are not asserted equal. -/
namespace ColdStartV13.V0808InitialHEBRootProduct
open Set Filter MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal Gradient
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.RandomLengthDisintegration (pastLengths)
open ColdStartV13.KineticCanonicalFisherHistory (canonicalFisher)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808InitialRawPhase (rawRead rawRead_meas)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.V0808InitialRawMomentumBudget (continuous_momentum)
open ColdStartV13.V0808InitialSourceScoreMatch (score)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientReadJets (z normalizedRead)
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
noncomputable section
variable {d grid rows : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Q" => (Space d×(Space d×Space d))

/-- Exact physical root layout. These are the defining equations of
original onlyRoot / zeroLocal, not synthetic selectors on the tapes. -/
def rootOnly {n : ℕ} (i : Fin n) : ℝ := if i.val=0 then 1 else 0
def zeroLocal (p H : ℕ) : Reduction p H := fun _=>⟨0,by norm_num⟩

def pricedRead (H : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (s p : ℝ) (test : Q→ℝ≥0∞) :
    ℝ≥0∞ :=
  let β := precisionGain p
  let e := full β (retained grid H (zeroLocal grid H) s)
  ∫⁻ x,∫⁻ y,test (x,(readBlock (0:Fin (Total grid H+1)) y,
    z (Λ.condKernel x) β (normalizedRead β e y)))
    ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst ∂Λ.fst

/-- Pay the physical same-Γ high Frame fields with the genuine
root-only compact product: X, retained root Gaussian block, normalized
same likelihood momentum. The sole law input is the physical three-read
identity, not any bound on the cost or a second density. -/
theorem actual (F : Frame rows q L X) (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ)
    (step H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    {p : ℝ} (hp : 10≤p) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k)
    (hkP : ∀y,0<k y) (V : X→ℝ) {K : NNReal} (hV : LipschitzWith K (gradient V)) :
    let Λ := phaseLaw F depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ hist (step+1)).1
    let β := precisionGain p
    let ρ := momentumObservedLaw Λ β (√(1-β^2))
    let n := (paddedRows grid H nw g₁ g₂).length
    let ζ : Fin n→ℝ := rootOnly
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let b := observedColumn (spareCompletion η) (Fin.last n) β
    ρ.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    ∀ (E : State d (n+1)≃State d (n+1)), Continuous E → Continuous E.symm →
      let Γ := (rawLaw F depth ξ hist step H nw time g₁ g₂ paths ζ p).map E
      let u := score k V ∘ (rawRead b ∘ E.symm)
      let I := ENNReal.ofReal (canonicalFisher F depth ξ V (step+1) (pastLengths (step+1) hist))
      let s := sampleLength (1/16) g₁ g₂
      let Z := momentum k β ∘ (rawRead b ∘ E.symm)
      ∀ (U W : State d (n+1)→X) (lag : Q→X) (weighted : Q→ℝ≥0∞),
        Measurable lag → Measurable weighted →
        let R := fun y : State d (n+1)=>((E.symm y).1,(readBlock 0 (E.symm y).2,Z y))
        (∀ φ : Q→ℝ≥0∞,Measurable φ →
          (∫⁻y,φ (R y) ∂Γ)=pricedRead (grid:=grid) H Λ s p φ) →
        (∀ᵐ y ∂Γ,U y=u y+lag (R y)) →
        (∀ᵐ y ∂Γ,ENNReal.ofReal (‖W y‖^2)≤weighted (R y)) →
        MemLp u 2 Γ ∧
        (∫⁻ y,ENNReal.ofReal (‖U y‖^2+‖W y‖^2) ∂Γ)≤
          2*I+(2*pricedRead (grid:=grid) H Λ s p (fun r=>ENNReal.ofReal (‖lag r‖^2))+
            pricedRead (grid:=grid) H Λ s p weighted) := by
  intro Λ β ρ n ζ η b hK E hE hi Γ u I s Z U W lag weighted mLag mW R hRead hU hW
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ hist (step+1)).1
  have hζ (i : Fin n) : 0≤ζ i∧ζ i≤1 := by
    unfold ζ rootOnly
    split_ifs <;> norm_num
  have mZ : Measurable Z :=
    (continuous_momentum k hk hkP β).measurable.comp ((rawRead_meas b).comp hi.measurable)
  have mR : Measurable R :=
    (measurable_fst.comp hi.measurable).prodMk
      (((readBlock (d:=d) (0:Fin (n+1))).continuous.measurable.comp
        (measurable_snd.comp hi.measurable)).prodMk mZ)
  have mCost : Measurable (fun r=>ENNReal.ofReal (‖lag r‖^2)) :=
    (mLag.norm.pow_const 2).ennreal_ofReal
  obtain ⟨hMem,hCost⟩ := V0808InitialHEBChosenPaid.actual F depth ξ hist step H nw time
    hg g₁ g₂ paths hpaths ζ (fun i=>(hζ i).1) (fun i=>(hζ i).2)
    hp k hk hkP V hV hK E hE hi
  have h := hCost U (lag ∘ R) W (weighted ∘ R) (mCost.comp mR).aemeasurable hU hW
  change (∫⁻ y,ENNReal.ofReal (‖U y‖^2+‖W y‖^2) ∂Γ)≤
    2*I+(2*(∫⁻y,ENNReal.ofReal (‖lag (R y)‖^2) ∂Γ)+(∫⁻y,weighted (R y) ∂Γ)) at h
  rw [hRead _ mCost,hRead weighted mW] at h
  exact ⟨hMem,h⟩

end
end ColdStartV13.V0808InitialHEBRootProduct

#assert_standard_axioms ColdStartV13.V0808InitialHEBRootProduct.actual
#print axioms ColdStartV13.V0808InitialHEBRootProduct.actual
