import ColdStartV13.V0806InitialPricedChart
import ColdStartV13.VisitNativeUnitTameDensity
import ColdStartV13.VisitStackAuxiliaryFullLabels

/-! Gaussian envelopes and relative first-derivative control of the true
observed density at continuous initial time. The statement takes the
already pinned initial chart, not a fresh chart or a new density at an
independently selected observation law. -/
namespace ColdStartV13.V0806InitialDensityEnvelope
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitTerminalUnitTaggedDensity (inputLaw)
open ColdStartV13.VisitTerminalAllLabels (size paths paths_inj)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitActualMixedGainTape (paddedRows_length)
open ColdStartV13.VisitReducedInitialRow (paddedRows)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitStackPriceCalculus (Priced)
noncomputable section
variable {d : ℕ}

def Pushed {n : ℕ} (μ : Measure (State d n)) (E : State d n≃State d n) : Prop :=
  ∃ f, μ=densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧ TameRatio f 1 ∧
    let g := fun y=>|(fderiv ℝ E.symm y).det| * f (E.symm y)
    μ.map E=densityLaw (vol d n) g ∧ ContDiff ℝ 2 g ∧ TameRatio g 1 ∧ ∀y,0<g y

theorem pushed {n : ℕ} (μ : Measure (State d n)) (E : State d n≃State d n)
    (he : ContDiff ℝ 3 E) (hi : ContDiff ℝ 3 E.symm) (hP : Priced E) (hI : Priced E.symm)
    (h : ∃ f, μ=densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧ TameRatio f 1) :
    Pushed μ E := by
  obtain ⟨f,hμ,hf,hT⟩ := h
  let : (vol d n).IsAddHaarMeasure := by unfold vol; infer_instance
  obtain ⟨hL,hg,hTg⟩ := VisitTameChartDensity.tame_density_after_priced_chart
    (vol d n) E he hi hP hI f hf hT
  refine ⟨f,hμ,hf,hT,hμ ▸ hL,hg,hTg,?_⟩
  intro y
  obtain ⟨_,_,B,_,b,_,_,hB,_,_,_,_,hLow,_⟩ := hTg
  exact (mul_pos hB (Real.exp_pos _)).trans_le (hLow y)

theorem reindexed {n m : ℕ} (hh : n=m) (μ : Measure (State d n))
    (h : ∃ f, μ=densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧ TameRatio f 1) :
    ∃ f, reindex hh μ=densityLaw (vol d m) f ∧ ContDiff ℝ 2 f ∧ TameRatio f 1 := by
  subst m
  exact h

/-- Both β=1 and finite precisions are genuine original tagged sources
on one fixed ambient chart, with their own raw density functions. -/
theorem actual (D : Data d) (h : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (e : Tape (Space d) 0≃Tape (Space d) 0)
    (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm)
    (hRead : ∀ x z,e (x,z)=(x,initialMomentumAt D.frame D.p1 ((2*t,x),z))) :
    let r : Slots (M D.p h) 0 := .root (slot none)
    let hr : r.rows.Nodup := List.nodup_singleton _
    let E := chart r hr e
    ∀ {ξ : ℝ},0<ξ → ∀ (history : ℕ→ℝ×ℝ) (j time : ℕ) (a b : ℝ)
      (ζ : Fin (paddedRows D.p (h+1) (size D.p h) a b).length→ℝ),
      (∀ i,0≤ζ i) → (∀ i,ζ i≤1) →
      let hh := congrArg (·+1) (paddedRows_length D.p (h+1) (size D.p h) a b)
      Pushed (reindex hh (inputLaw D.frame h ξ history j (h+1) (size D.p h) time a b (paths D.p h) ζ)) E ∧
      ∀ {p : ℝ},10≤p →
        Pushed (reindex hh (rawLaw D.frame h ξ history j (h+1) (size D.p h) time a b (paths D.p h) ζ p)) E := by
  intro r hr E ξ hξ history j time a b ζ hζ hζ' hh
  obtain ⟨hP,hI⟩ := V0806InitialPricedChart.priced D (slot (p:=D.p) (h:=h) none) ht e he hi hRead
  obtain ⟨hC,hCi⟩ := VisitTraceExtension.parallelChart_jets r.pack r.fill (pack_fill r hr) e he hi
  constructor
  · exact pushed _ E hC hCi hP hI (reindexed hh _ (VisitNativeUnitTameDensity.raw D.frame h hξ history j
      (h+1) (size D.p h) time D.p1 a b (paths D.p h) (paths_inj D.p h) ζ hζ hζ'))
  · intro p hp
    have h0 := VisitActualRawGaussianBounds.actual_native_raw_gaussian_bounds D.frame h hξ history j
      (h+1) (size D.p h) time D.p1 a b (paths D.p h) (paths_inj D.p h) ζ hζ hζ' hp
    obtain ⟨f,hf,hC₀,_,⟨K,hK,hRat⟩,U,c,L,b',hU,hc,hL,hb',hUp,hLow⟩ := h0
    have hT : TameRatio f 1 := ⟨hC₀.of_le (by norm_num),U,L,c,b',K,
      hU,hL,hc,hb',hK.le,hUp,hLow,fun x=>by simpa only [pow_one] using hRat x⟩
    exact pushed _ E hC hCi hP hI (reindexed hh _ ⟨f,hf,hC₀,hT⟩)

#print axioms actual
end
end ColdStartV13.V0806InitialDensityEnvelope

#assert_standard_axioms ColdStartV13.V0806InitialDensityEnvelope.actual
