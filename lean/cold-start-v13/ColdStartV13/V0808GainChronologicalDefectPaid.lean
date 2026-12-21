import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainBookPairedFixedRoot
import ColdStartV13.V0808GainBookPairedOutputMaterial
import ColdStartV13.V0808GainBookPairedEnteringMaterial
import ColdStartV13.V0808GainBookPairedSignedNativeOmegaAv
import ColdStartV13.V0808GainBookTrueAverage
import ColdStartV13.V0808GainStockScoreChronological

/-! Keep the native chronological position defect instead of dropping
it in the Hilbert-mark sum. The original true bank pays root, entering
and output rows; the signed bank directly pays the signed grid row. -/
namespace ColdStartV13.V0808GainChronologicalDefectPaid
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledRetainedColumn (Reduction)
open ClockScheduledHstarPrice (Data)
open VisitStackAuxiliaryFullLabels (M N)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitActualPathHessianPrice (pathRadius)
open VisitCoefficientSourceAddresses (output prefixAddr grid)
open VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open VisitNativeTranslatedReference (ref)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitStackFullSourceLaw (rawLog)
open VisitStackOriginalWeightedScore (dx)
open VisitJointPhaseWhite (Joint)
open VisitGrid (Cube)
open VisitCoefficientNativeOmegaTonelli (clip_eq survival_support)
open VisitLengthEnds (cutoffConstant)
open VisitLengthDensity (law)
open ClockSurvivalTablePrice (survivalMeasure)
open OuterTableColumns (bracketMeasure)
open V0808GainBookTrueAverage (qPrice height)
open V0808GainBookTrueBank (S)
open V0808GainBookTrueWordPay (τ)
open V0808GainBookAncestorClock (withCurrent)
open ColdStartV13.VisitLocalActualRayEnvelope (boxNode)
open VisitGrid (outIndex)
open V0808GainLiteralRootBook (RootMaterial)
open V0808GainLiteralLocalBookAddress (LocalMaterial)
open V0808GainLiteralEnteringBook (EnteringMaterial)
open V0808GainAvTail (bill)
open V0808GainStockScoreChronological (Admissible)
open GibbsCurvature
open scoped ENNReal ContDiff
noncomputable section
set_option maxHeartbeats 1000000
variable {d h : ℕ}
local notation "X" => Space d
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "S₀" C:max => State d (M (Data.p C) h)
private def paidPrior (C : Data d) : Measure X := gibbs (scaledPotential C.U C.a)

def profile (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (E : S₀ C≃S₀ C) (D : A C→L[ℝ]X) (r : ℝ)
    (k : ℝ→Joint X→ℝ) (s p : ℝ) : ℝ≥0∞ :=
  let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
  let L := fun y=>Real.log (obs E (raw (k p) b) y/ref (paidPrior C) r D y)
  let L₀ := rawLog (paidPrior C) (raw (k p) b)
  ∫⁻y,ENNReal.ofReal (‖dx (fderiv ℝ L y-fderiv ℝ L₀ (E.symm y))‖^2) ∂observed Λ ζ s p H E

/-- Descend the paid pointwise defect to the original two lengths
using the same true bank. This is a numeric upper position input,
not a new assumption about the mixed trace. -/
theorem trueBank : ∃ Amin : ℕ,∀ (C : Data d),Amin≤C.A →
    ∀ (u : C.ClockChoice) {t : ℝ},t∈Icc (0:ℝ) (1/2) →
    ∀ (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
      (ν : Measure X) [IsProbabilityMeasure ν],
      klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    ∀ (Ip : ℝ≥0∞) (ζ : Reduction C.p C.H) (V : ℝ→ℝ→ℝ≥0∞),
    (∀s∈Icc (0:ℝ) (1/16),∀p≥10,V s p≤qPrice C*S C (height C) u t Λ ζ s p) →
    let P := qPrice C*VisitTerminalAllMarkOmega.charge C.q
    let F := fun s=>∫⁻p,V s (max 10 p) ∂bracketMeasure C.L
    (∫⁻s,F s ∂survivalMeasure d step)≤P*ENNReal.ofReal C.a*bill C step Λ ν Ip ∧
    (∫⁻s,F s ∂law d step)≤(ENNReal.ofReal (cutoffConstant C.L)*P+V0808GainTailNumerics.coeff C)*
      ENNReal.ofReal C.a*bill C step Λ ν Ip := by
  obtain ⟨Amin,hStock⟩ := V0808GainBookTrueAverage.actual
  refine ⟨Amin,?_⟩
  intro C hA u t ht step Λ hΛ ν hν hKL Ip ζ V hV P F
  obtain ⟨hΩ,hAv⟩ := hStock d C hA u ht step Λ ν hKL Ip ζ
  constructor
  · refine le_trans ?_ hΩ
    apply lintegral_mono_ae
    filter_upwards [survival_support d step] with s hs
    apply lintegral_mono
    intro p
    rw [clip_eq hs]
    exact hV s hs (max 10 p) (le_max_left _ _)
  · refine le_trans ?_ hAv
    apply lintegral_mono_ae
    filter_upwards [VisitInitialLengthAvPrimitive.length_support d step] with s hs
    apply lintegral_mono
    intro p
    exact hV s (by simpa only [VisitLengthDensity.hi] using hs) (max 10 p) (le_max_left _ _)

theorem rootPoint (C : Data d) (H : C.H=h+1) (u : C.ClockChoice) (t : ℝ)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (E : S₀ C≃S₀ C) (c : Fin (M C.p h)→ℝ)
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm) (hRoot : RootMaterial C E c t)
    (k : ℝ→Joint X→ℝ) (hk : Admissible Λ k)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    profile C H Λ ζ E (lift c).adjoint (1-t^2) k s p≤
      qPrice C*S C H u t Λ ζ s p := by
  obtain ⟨hK,hKP,hLaw⟩ := hk p hp
  refine le_trans ?_ (V0808GainBookPairedFixedRoot.actual C H u t Λ ζ hs hp (k p) hK hKP hLaw E c hE hI hRoot)
  exact lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _)))

theorem outputPaid :
    ∃ Amin : ℕ,∀ (C : Data d),Amin≤C.A →
    ∀ (step : ℕ) {t : ℝ},t∈Icc (0:ℝ) (1/2) →
    ∀ (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
      (ν : Measure X) [IsProbabilityMeasure ν],
      klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    ∀ (Ip : ℝ≥0∞) (ζ : Reduction C.p C.H)
      (w : N C.p (C.H-1))
      (E : State d (M C.p (C.H-1))≃State d (M C.p (C.H-1))) (c : Fin (M C.p (C.H-1))→ℝ),
    LocalMaterial C (height C) w u none E c →
    ∀ (k : ℝ→Joint X→ℝ),Admissible Λ k →
    let j := output C (root C w) (branch C (height C) w)
    let U := fun s=>∫⁻p,profile C (height C) Λ ζ E (lift c).adjoint
      ((pathRadius (C.w t u j).d)^2) k s (max 10 p) ∂bracketMeasure C.L
    let P := qPrice C*VisitTerminalAllMarkOmega.charge C.q
    (∫⁻s,U s ∂survivalMeasure d step)≤P*ENNReal.ofReal C.a*bill C step Λ ν Ip ∧
    (∫⁻s,U s ∂law d step)≤(ENNReal.ofReal (cutoffConstant C.L)*P+V0808GainTailNumerics.coeff C)*
      ENNReal.ofReal C.a*bill C step Λ ν Ip := by
  obtain ⟨Amin,hB⟩ := trueBank (d:=d)
  refine ⟨Amin,?_⟩
  intro C hA step t ht u Λ _ ν _ hKL Ip ζ w E c hMat k hk j U P
  have hh : C.H-1≤C.k := (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
  obtain ⟨R,Q,θ,_,_,hPoint⟩ := V0808GainBookPairedOutputMaterial.actual C (height C) hh w ht u Λ ζ E c hMat
  let i := root C w
  let a := branch C (height C) w
  let l := List.ofFn a.2
  let cl := withCurrent C l (fun _ _=>u i a)
  have hτ : τ C i.val∈Icc (0:ℝ) (1/2) := by
    have h := ColdStartV13.QuadratureError.node_mem_unitInterval ((2^C.p)^2) i.val
    exact ⟨by unfold τ; linarith [h.1],by unfold τ; linarith [h.2]⟩
  refine hB C hA cl hτ step Λ ν hKL Ip ζ
    (profile C (height C) Λ ζ E (lift c).adjoint ((pathRadius (C.w t u j).d)^2) k) ?_
  intro s hs p hp
  obtain ⟨hK,hKP,hLaw⟩ := hk p hp
  refine le_trans ?_ (hPoint hs hp (k p) hK hKP hLaw)
  exact lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _)))


theorem rootPaid :
    ∃ Amin : ℕ,∀ (C : Data d),Amin≤C.A →
    ∀ (step : ℕ) (t : ℝ) (_ht : t∈Icc 0 (1/2))
      (_u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
      (ν : Measure X) [IsProbabilityMeasure ν],
      klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    ∀ (Ip : ℝ≥0∞) (ζ : Reduction C.p C.H)
      (E : State d (M C.p (C.H-1))≃State d (M C.p (C.H-1))) (c : Fin (M C.p (C.H-1))→ℝ),
    ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm → RootMaterial C E c t →
    ∀ (k : ℝ→Joint X→ℝ),Admissible Λ k →
    let U := fun s=>∫⁻p,profile C (height C) Λ ζ E (lift c).adjoint
      (1-t^2) k s (max 10 p) ∂bracketMeasure C.L
    let P := qPrice C*VisitTerminalAllMarkOmega.charge C.q
    (∫⁻s,U s ∂survivalMeasure d step)≤P*ENNReal.ofReal C.a*bill C step Λ ν Ip ∧
    (∫⁻s,U s ∂law d step)≤(ENNReal.ofReal (cutoffConstant C.L)*P+V0808GainTailNumerics.coeff C)*
      ENNReal.ofReal C.a*bill C step Λ ν Ip := by
  obtain ⟨Amin,hB⟩ := trueBank (d:=d)
  refine ⟨Amin,?_⟩
  intro C hA step t ht u Λ _ ν _ hKL Ip ζ E c hE hI hMat k hk U P
  exact hB C hA u ht step Λ ν hKL Ip ζ
    (profile C (height C) Λ ζ E (lift c).adjoint (1-t^2) k)
    (fun _ hs _ hp=>rootPoint C (height C) u t Λ ζ E c hE hI hMat k hk hs hp)

theorem enteringPaid :
    ∃ Amin : ℕ,∀ (C : Data d),Amin≤C.A →
    ∀ (step : ℕ) {t : ℝ},t∈Icc (0:ℝ) (1/2) →
    ∀ (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
      (ν : Measure X) [IsProbabilityMeasure ν],
      klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    ∀ (Ip : ℝ≥0∞) (ζ : Reduction C.p C.H)
      (w : N C.p (C.H-1))
      (E : State d (M C.p (C.H-1))≃State d (M C.p (C.H-1))) (c : Fin (M C.p (C.H-1))→ℝ),
    EnteringMaterial C (height C) w E c →
    ∀ (k : ℝ→Joint X→ℝ),Admissible Λ k →
    let j := prefixAddr C (root C w) (branch C (height C) w)
    let U := fun s=>∫⁻p,profile C (height C) Λ ζ E (lift c).adjoint
      ((pathRadius (C.w t u j).d)^2) k s (max 10 p) ∂bracketMeasure C.L
    let P := qPrice C*VisitTerminalAllMarkOmega.charge C.q
    (∫⁻s,U s ∂survivalMeasure d step)≤P*ENNReal.ofReal C.a*bill C step Λ ν Ip ∧
    (∫⁻s,U s ∂law d step)≤(ENNReal.ofReal (cutoffConstant C.L)*P+V0808GainTailNumerics.coeff C)*
      ENNReal.ofReal C.a*bill C step Λ ν Ip := by
  obtain ⟨Amin,hB⟩ := trueBank (d:=d)
  refine ⟨Amin,?_⟩
  intro C hA step t ht u Λ _ ν _ hKL Ip ζ w E c hMat k hk j U P
  have hh : C.H-1≤C.k := (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
  obtain ⟨v,l,hl,R,Q,_,_,hPoint⟩ :=
    V0808GainBookPairedEnteringMaterial.actual C (height C) hh w ht u Λ ζ E c hMat
  let i := root C w
  let cl := withCurrent C l (fun _ _=>(boxNode (outIndex v)).1)
  have hτ : τ C i.val∈Icc (0:ℝ) (1/2) := by
    have h := ColdStartV13.QuadratureError.node_mem_unitInterval ((2^C.p)^2) i.val
    exact ⟨by unfold τ; linarith [h.1],by unfold τ; linarith [h.2]⟩
  refine hB C hA cl hτ step Λ ν hKL Ip ζ
    (profile C (height C) Λ ζ E (lift c).adjoint ((pathRadius (C.w t u j).d)^2) k) ?_
  intro s hs p hp
  obtain ⟨hK,hKP,hLaw⟩ := hk p hp
  refine le_trans ?_ (hPoint hs hp (k p) hK hKP hLaw)
  exact lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _)))

theorem signedPaid :
    ∃ Amin : ℕ,∀ (C : Data d),Amin≤C.A →
    ∀ (step : ℕ) {t : ℝ},t∈Icc (0:ℝ) (1/2) →
    ∀ (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
      (ν : Measure X) [IsProbabilityMeasure ν],
      klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    ∀ (Ip : ℝ≥0∞) (ζ : Reduction C.p C.H)
      (w : N C.p (C.H-1)) (node : Cube C.p)
      (E : State d (M C.p (C.H-1))≃State d (M C.p (C.H-1))) (c : Fin (M C.p (C.H-1))→ℝ),
    LocalMaterial C (height C) w u (some node) E c →
    ∀ (k : ℝ→Joint X→ℝ),Admissible Λ k →
    let j := grid C (root C w) (branch C (height C) w) node
    let U := fun s=>∫⁻p,profile C (height C) Λ ζ E (lift c).adjoint
      ((pathRadius (C.w t u j).d)^2) k s (max 10 p) ∂bracketMeasure C.L
    (∫⁻s,U s ∂survivalMeasure d step)≤
      V0808GainBookPairedSignedNativeOmegaAv.Ωcharge C*ENNReal.ofReal C.a*bill C step Λ ν Ip ∧
    (∫⁻s,U s ∂law d step)≤
      V0808GainBookPairedSignedNativeOmegaAv.Avcharge C*ENNReal.ofReal C.a*bill C step Λ ν Ip := by
  obtain ⟨Amin,hB⟩ := V0808GainBookPairedSignedNativeOmegaAv.actual
  refine ⟨Amin,?_⟩
  intro C hA step t ht u Λ _ ν _ hKL Ip ζ w node E c hMat k hk j U
  obtain ⟨R,P,_,hV⟩ := hB C hA step ht u Λ ν hKL Ip ζ w node E c hMat
  obtain ⟨hΩ,hAv⟩ := hV k hk
  constructor
  · refine le_trans ?_ hΩ
    apply lintegral_mono
    intro s
    apply lintegral_mono
    intro p
    exact lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _)))
  · refine le_trans ?_ hAv
    apply lintegral_mono
    intro s
    apply lintegral_mono
    intro p
    exact lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _)))

#assert_standard_axioms ColdStartV13.V0808GainChronologicalDefectPaid.trueBank
#assert_standard_axioms ColdStartV13.V0808GainChronologicalDefectPaid.rootPoint
#assert_standard_axioms ColdStartV13.V0808GainChronologicalDefectPaid.outputPaid
#assert_standard_axioms ColdStartV13.V0808GainChronologicalDefectPaid.rootPaid
#assert_standard_axioms ColdStartV13.V0808GainChronologicalDefectPaid.enteringPaid
#assert_standard_axioms ColdStartV13.V0808GainChronologicalDefectPaid.signedPaid
end
end ColdStartV13.V0808GainChronologicalDefectPaid
