import ColdStartV13.VisitStackAuxiliaryBPActualUpperDensity
import ColdStartV13.VisitActualRawGaussianBounds
import ColdStartV13.VisitTerminalSameDensityTame
import ColdStartV13.V0903SelectedChart
import ColdStartV13.StandardAxiomAudit

/-! Gaussian envelopes for the true finite-p whole-tree upper density.
The explicit k used in Ω is not reselected when bounding the KL. -/
namespace ColdStartV13.V0903QuantitativeUpperTame
open Set Real MeasureTheory ProbabilityTheory
open VisitArrayConditioning VisitNativeAncestralDensity VisitNativeTraceRead
open VisitSparePhysical VisitSubarrayCoordinates VisitJointPhaseWhite VisitObservedPhaseWhite
open VisitActualNativeMomentumEnergy VisitAmbientGainPDE VisitChartContinuity RelativeDeBruijn
open VisitReducedInitialRow VisitReducedArrayGainGeometry VisitActualMixedGainTape
open ComparisonTableTree VisitController ScheduledComparisonLaw VisitFiniteGaussianProjection
open VisitStackPriceCalculus VisitStackFiniteJetEnvelope
open VisitTerminalAllNodeTape VisitTerminalFullArrayPack VisitTerminalRealizeInput
open VisitTerminalAllLabels VisitContinuousReadoutGrowth VisitLocalActualRayEnvelope
open VisitEdropNativeImpulseMap VisitTriangularTrace
open scoped ContDiff
noncomputable section
variable {d : ℕ}

/-- Price the identical selected chart, not a new one on each fibre. -/
theorem canonical (D : ClockScheduledHstarPrice.Data d)
    (C : State d (M D.p (D.H-1))≃State d (M D.p (D.H-1)))
    (hC : ⇑C=chartMap D.frame 0 0) : Priced C ∧ Priced C.symm := by
  let h:=D.H-1
  have hh : h≤D.k := by
    have hh' : D.H≤D.k := Nat.div_le_self _ _
    omega
  have hA : 90≤D.A := by have ht:=D.hA;omega
  obtain ⟨E,he,hi,_,_,read⟩ := VisitTerminalSharpShear.actual hA D.k16 rfl D.cut
    D.hk D.hsc D.hU D.hlip D.x₀ D.hmode h hh
  obtain ⟨_,_,hR,_,_⟩ := VisitTerminalFullArrayPack.actual E he hi
  have bank := VisitTerminalAllNodeFiniteJets.same_bank hA D.k16 rfl D.cut D.hk D.hsc
    D.hU D.hlip D.x₀ D.hmode h 2 E (fun a b z=>⟨(read a b z).2.2.1,
      (read a b z).2.1,(read a b z).2.2.2⟩)
  have jets := VisitTerminalNativeAllDensityJets.ambient E bank.1 bank.2
  have same : ⇑(native E)=chartMap D.frame 0 0 := by
    apply V0903SelectedChart.actual D.frame D.p1 0 0 (native E) E rfl
    intro x
    let z : ComparisonPhysicalDraws.Input (D.s*D.A) (h+1) d :=
      draw 0 0 (pack (D.s*D.A) h d x)
    have hz : source 0 0 z=pack (D.s*D.A) h d x := realized 0 0 _
    have hx : z.1.1=x.1 :=
      congrArg (fun y : B (D.s*D.A) h d=>y.1.1) hz
    obtain ⟨hY,_,hB,hN⟩ := read 0 0 z
    rw [hz,←hR x] at hY hB hN
    exact ⟨hY,hx ▸ hB,hN⟩
  have eq : C=native E := Equiv.ext (fun x=>congrFun (hC.trans same.symm) x)
  rw [eq]
  exact ⟨VisitTerminalSameDensityTame.priced _ jets.1,VisitTerminalSameDensityTame.priced _ jets.2⟩

theorem actual {grid rows : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (hist : ℕ→ℝ×ℝ)
    (step H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1)
    {p : ℝ} (hp : 10≤p) (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (pk : ∀x,0<k x)
    {m : ℕ} (e : (paddedRows grid H nw g₁ g₂).length=m)
    (C : State d (m+1)≃State d (m+1)) (hC : ContDiff ℝ 3 C) (hI : ContDiff ℝ 3 C.symm)
    (pc : Priced C) (pi : Priced C.symm) :
    let Λ := phaseLaw F depth ξ hist (step+1)
    let β := precisionGain p
    let η : Fin m→ℝ := fun i=>reduced (paddedCoeff grid H nw g₁ g₂) ζ (i.cast e.symm)
    let b := observedColumn (spareCompletion η) (Fin.last m) β
    let Γ := reindex (congrArg (·+1) e) (rawLaw F depth ξ hist step H nw time g₁ g₂ paths ζ p)
    let g := obs C (raw k b)
    (momentumObservedLaw Λ β (sqrt (1-β^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint (Space d))) k →
    Γ.map C=densityLaw (vol d (m+1)) g ∧ ContDiff ℝ 2 g ∧ (∀x,0<g x) ∧ TameRatio g 1 := by
  intro Λ β η b Γ g hLaw
  have rawlaw := VisitTerminalRoughBPRawDensity.actual F depth ξ hist step H nw time
    hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp k hk e hLaw
  obtain ⟨law,hgc,hgp⟩ := VisitStackAuxiliaryBPPackedDensityLaw.upper Γ b k hk pk rawlaw C hC hI
  obtain ⟨f,hl,hf,_,⟨R,hR,hDr⟩,A,a,B,b₀,hA,ha,hB,hb,hU,hL⟩ :=
    VisitActualRawGaussianBounds.actual_native_raw_gaussian_bounds F depth hξ hist step H nw time
      hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  have ht : TameRatio f 1 := ⟨hf.of_le (by norm_num),A,B,a,b₀,R,hA,hB,ha,hb,hR.le,hU,hL,
    fun x=>by simpa only [pow_one] using hDr x⟩
  obtain ⟨g',hl',hc',ht'⟩ := VisitNativeUnitTameDensity.observed Γ C hC hI pc pi
    (VisitTerminalSameDensityTame.reindexed (congrArg (·+1) e) _ ⟨f,hl,hf,ht⟩)
  have hp' : ∀x,0≤g' x := by
    obtain ⟨_,_,L,_,c,_,_,hL₀,_,_,_,_,hle,_⟩ := ht'
    exact fun x=>(mul_pos hL₀ (exp_pos _)).le.trans (hle x)
  let : (vol d (m+1)).IsAddHaarMeasure := by unfold vol; infer_instance
  have eq := VisitTerminalSameDensityTame.same (vol d (m+1)) g g' hgc.continuous hc'.continuous
    (fun x=>(hgp x).le) hp' (law.symm.trans hl')
  exact ⟨law,hgc,hgp,eq.symm ▸ ht'⟩
end
end ColdStartV13.V0903QuantitativeUpperTame
#assert_standard_axioms ColdStartV13.V0903QuantitativeUpperTame.canonical
#assert_standard_axioms ColdStartV13.V0903QuantitativeUpperTame.actual
