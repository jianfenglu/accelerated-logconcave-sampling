import ColdStartV13.V0806InitialAllDensityJets
import ColdStartV13.VisitGainTimeInitialFourthScale
import ColdStartV13.VisitPostChartNative

/-! The numerical fourth moment of the absolute position score of
the original tagged finite-precision density on the pinned continuous
initial chart. Density uniqueness applies in particular to the one
analytic version used for all spatial derivatives and projections. -/
namespace ColdStartV13.V0806InitialChartFourth
open Set MeasureTheory Module ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitTerminalAllLabels (size paths paths_inj)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitActualMixedGainTape (paddedRows_length)
open ColdStartV13.VisitReducedInitialRow (paddedRows)
open ColdStartV13.VisitPostChartFourthTransport (fourth price)
open ColdStartV13.VisitPostChartPhysicalRaw (rawCap)
open ColdStartV13.VisitActualTameRetained (rawLaw_probability)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open scoped ENNReal ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def Paid (D : Data d) (h : ℕ) (E : State d (M D.p h)≃State d (M D.p h)) (K : ℕ) : Prop :=
  ∀ (history : ℕ→ℝ×ℝ) (j time : ℕ) (a b : ℝ)
    (ζ : Fin (paddedRows D.p (h+1) (size D.p h) a b).length→ℝ),
    (∀ i,0≤ζ i) → (∀ i,ζ i≤1) → ∀ {p : ℝ},10≤p →
    let hh := congrArg (·+1) (paddedRows_length D.p (h+1) (size D.p h) a b)
    let μ := rawLaw D.frame h (Precision.ξ D.A D.k D.κ) history j (h+1) (size D.p h)
      time a b (paths D.p h) ζ p
    let ν := (reindex hh μ).map E
    ∀ f, Continuous f → (∀ x,0≤f x) → ν=densityLaw (vol d (M D.p h)) f →
      fourth ν f≤ENNReal.ofReal ((2:ℝ)^(D.L*K))

/-- The exponent is independent of the entering history, the precision,
the signed draw coefficients, and the initial continuous time. -/
theorem actual : ∃ K : ℕ,∀ (D : Data d) (h : ℕ),D.H=h+1 →
    ∀ {t : ℝ}, t∈Icc 0 (1/2) → ∀ e : Tape X 0≃Tape X 0,
      ContDiff ℝ 3 e → ContDiff ℝ 3 e.symm →
      (∀ x z,e (x,z)=(x,initialMomentumAt D.frame D.p1 ((2*t,x),z))) →
      let r : Slots (M D.p h) 0 := .root (slot none)
      let hr : r.rows.Nodup := List.nodup_singleton _
      Paid D h (chart r hr e) K := by
  obtain ⟨K,hK⟩ := VisitGainTimeInitialFourthScale.scheduled (d:=d)
  refine ⟨K,?_⟩
  intro D h height t ht e he hi hRead r hr
  let E := chart r hr e
  let ξ := Precision.ξ D.A D.k D.κ
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters D.hA (zero_le_one.trans D.hk) D.hku).2.1
  obtain ⟨hC,hI⟩ := VisitTraceExtension.parallelChart_jets r.pack r.fill (pack_fill r hr) e he hi
  obtain ⟨hInv,hJet⟩ := V0806InitialPricedChart.numeric D (slot (p:=D.p) (h:=h) none) ht e he hRead
  have hI10 (x : State d (M D.p h)) : ‖fderiv ℝ E.symm (E x)‖≤10 :=
    (show ‖fderiv ℝ E.symm (E x)‖≤2 from norm_fderiv_le_of_lipschitz ℝ hInv).trans (by norm_num)
  have hH (x : State d (M D.p h)) : ‖fderiv ℝ (fderiv ℝ E) x‖≤117440512 :=
    (hJet x).trans (by norm_num)
  intro history j time a b ζ hζ hζ' p hp hh μ ν f hf hpos hLaw
  let n := M D.p h
  let : IsProbabilityMeasure μ := rawLaw_probability D.frame h ξ history j (h+1) (size D.p h)
    time a b (paths D.p h) ζ p
  have hs := VisitPostChartPhysicalRaw.native D.frame h hξ history j (h+1) (size D.p h) time D.p1
    a b (paths D.p h) (paths_inj D.p h) ζ hζ hζ' hp
  obtain ⟨g,hg,hgC,hgpos,hg4⟩ := VisitPostChartNative.reindexed hh μ hs E hC hI
    (by norm_num : 0≤(10:ℝ)) (by norm_num : 0≤(117440512:ℝ)) hI10 hH
  let : (vol d n).IsAddHaarMeasure := by unfold vol; infer_instance
  have eq := V0806InitialAllDensityJets.unique_density (vol d n) f g hf hgC.continuous hpos
    (fun x=>(hgpos x).le) (hLaw.symm.trans hg)
  rw [eq]
  refine hg4.trans ?_
  have hEq : D.H-1=h := by omega
  let Q := ENNReal.ofReal (rawCap d ((paddedRows D.p (h+1) (size D.p h) a b).length+1) ξ)
  change price (finrank ℝ X+finrank ℝ (ArraySpace n d)) 10 117440512 Q≤_
  have hQ : Q=ENNReal.ofReal (rawCap d n ξ) := congrArg (fun w=>ENNReal.ofReal (rawCap d w ξ)) hh
  rw [hQ]
  let widthPrice (w : ℕ) := price (finrank ℝ X+finrank ℝ (ArraySpace w d)) 10 117440512
    (ENNReal.ofReal (rawCap d w ξ))
  change widthPrice n≤_
  have hB : widthPrice ((paddedRows D.p (D.H-1+1) (size D.p (D.H-1)) a b).length+1)≤_ := hK D a b
  have hw : (paddedRows D.p (D.H-1+1) (size D.p (D.H-1)) a b).length+1=n :=
    (VisitGainTimeInitialFourthScale.exact_width D a b).trans (congrArg (M D.p) hEq)
  rwa [hw] at hB

/-- The analytic version and all its projected estimates carry the
numerical absolute position-score fourth bound together. -/
theorem analytic :
    ∃ K : ℕ,∀ (D : Data d) (h : ℕ),D.H=h+1 →
    ∀ {t : ℝ}, t∈Icc 0 (1/2) → ∀ e : Tape X 0≃Tape X 0,
      ContDiff ℝ 3 e → ContDiff ℝ 3 e.symm →
      (∀ x z,e (x,z)=(x,initialMomentumAt D.frame D.p1 ((2*t,x),z))) →
      let r : Slots (M D.p h) 0 := .root (slot none)
      let hr : r.rows.Nodup := List.nodup_singleton _
      let E := chart r hr e
      ∀ (history : ℕ→ℝ×ℝ) (j time : ℕ) (a b : ℝ)
        (ζ : Fin (paddedRows D.p (h+1) (size D.p h) a b).length→ℝ),
        (∀ i,0≤ζ i) → (∀ i,ζ i≤1) → ∀ {p : ℝ},10≤p →
        let ξ := Precision.ξ D.A D.k D.κ
        let hh := congrArg (·+1) (paddedRows_length D.p (h+1) (size D.p h) a b)
        let μ := rawLaw D.frame h ξ history j (h+1) (size D.p h) time a b (paths D.p h) ζ p
        let ν := (reindex hh μ).map E
        ∃ f,ν=densityLaw (vol d (M D.p h)) f ∧ (∀x,0<f x) ∧ ContDiff ℝ ω f ∧ TameRatio f 1 ∧
          (∀ n,∃ C≥1,∀x,‖iteratedFDeriv ℝ n f x‖≤C*(1+‖x‖)^((n+1)*n)*f x) ∧
          V0806RetainedGaussianTails.Retained ν volume f (fun n=>(n+1)*n) ∧
          fourth ν f≤ENNReal.ofReal ((2:ℝ)^(D.L*K)) := by
  obtain ⟨K,hK⟩ := actual (d:=d)
  refine ⟨K,?_⟩
  intro D h height t ht e he hi hRead r hr E history j time a b ζ hζ hζ' p hp ξ hh μ ν
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters D.hA (zero_le_one.trans D.hk) D.hku).2.1
  obtain ⟨f,hf,hfp,hC,hT,hR,hTail⟩ :=
    (V0806InitialAllDensityJets.actual D h ht e hRead hξ history j time a b ζ hζ hζ').2 hp
  exact ⟨f,hf,hfp,hC,hT,hR,hTail,
    hK D h height ht e he hi hRead history j time a b ζ hζ hζ' hp
      f hC.continuous (fun x=>(hfp x).le) hf⟩

#print axioms actual
#print axioms analytic
end
end ColdStartV13.V0806InitialChartFourth

#assert_standard_axioms ColdStartV13.V0806InitialChartFourth.actual
#assert_standard_axioms ColdStartV13.V0806InitialChartFourth.analytic
