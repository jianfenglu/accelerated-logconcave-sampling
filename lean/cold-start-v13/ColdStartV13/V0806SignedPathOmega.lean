import ColdStartV13.V0806SignedDensityFourth
import ColdStartV13.V0806SignedChronologicalStack
import ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical
import ColdStartV13.VisitStackAuxiliaryFixedLengthLikelihood
import ColdStartV13.V0806SignedHistoryFinite
import ColdStartV13.VisitStackAuxiliaryFixedLengthWDirectTail
import ColdStartV13.V0806SignedRoughOperator

/-! The original sharp survival estimate for W on *each* permitted signed
chronological observation path.  Its terminal gain is not set to zero.
The chart is chosen before the history, the precision, the reduced column
and the tested vector. -/
namespace ColdStartV13.V0806SignedPathOmega
open Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff BigOperators
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitTraceExtension (parallelChart_jets)
open ColdStartV13.VisitNativeTraceRead (pack_fill)
open ColdStartV13.VisitStackHstarNumerics (commonPrice)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitNativeTraceRead (Slots)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff (readMark markRow)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (cost displacement)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitGramGeometry (hsSq hs_nonneg)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.GibbsCurvature
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- This tariff is independent of the signed path, including its width
and endpoint clock, since k ≤ q⁻¹. -/
def amount (D : Data d) : ℝ≥0∞ :=
  ENNReal.ofReal (8*commonPrice D.q D.a)*((D.k+1:ℕ):ℝ≥0∞)

/-- Pointwise-in-precision rough cap on the same random mark and chart.
Unlike the survival estimate this also covers the shifted endpoint p⋆+6. -/
def Rough (D : Data d) (height : D.H=h+1)
    (C : State d (M D.p h)≃State d (M D.p h)) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) (k : ℝ→Joint X→ℝ) : Prop :=
  ∀ (ζ : Reduction D.p D.H) {s p : ℝ}, s∈Icc (0:ℝ) (1/16) → 10≤p →
    p≤VisitPrecisionAverage.endPoint D.L+6 →
    ∀v : Fin (M D.p h)→ℝ,(∑i,(v i)^2)≤4 →
      let b := column (height ▸ ζ : Reduction D.p (h+1)) s p
      let K := ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal)
      (∫⁻ y,cost C v b (k p) p y ∂observed Λ ζ s p height C)≤ENNReal.ofReal ((D.q⁻¹)^96)*K

theorem rough_of_first {n : ℕ} (D : Data d) (height : D.H=h+1)
    (r : Slots (M D.p h) n) (R : VisitStackScaleConjugacy.Radii n)
    (C : State d (M D.p h)≃State d (M D.p h))
    (hC : ContDiff ℝ 3 C) (hI : Continuous C.symm) (hFirst : V0806ChronologicalFirst.First D r R C)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (k : ℝ→Joint X→ℝ)
    (hk : ∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p)) :
    Rough D height C Λ ν k := by
  intro ζ s p hs hp hTop v hv
  have hb : 0≤528482304*D.q⁻¹^12*D.a :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr D.frame.q_pos.le) _)) D.pars.1.le
  have hg := V0806SignedRoughOperator.actual C (hC.differentiable (by norm_num))
    (VisitNativeChronologicalBridge.assignedRadius r R)
    (fun i=>(VisitNativeChronologicalBridge.assignedRadius_pos r R i).ne') hFirst.1 hb hFirst.2.2.1
  exact VisitStackAuxiliaryFixedLengthWDirectTail.actual D height Λ ν hKL ζ hs hp hTop C
    hC.continuous hI (k p) (hk p hp).1 (hk p hp).2.1 (hk p hp).2.2 v hv hg

/-- The finite-precision and integrated estimates for one specified
physical full-array chart, including the source-history density, the
uniform fourth-moment tariff and the shifted rough endpoint. -/
def PathBounds (D : Data d) (height : D.H=h+1)
    (C : State d (M D.p h)≃State d (M D.p h)) : Prop :=
    let ξ := Precision.ξ D.A D.k D.κ
    let ν := heatLaw (gibbs (scaledPotential D.U D.a)) 1
    V0806ChronologicalRegularity.Regular C ∧ V0806ChronologicalRegularity.Densities D C ∧
    (∃K : ℕ,V0806InitialDensityFourth.Paid D C K) ∧
    ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
    ∀ (history : ℕ→ℝ×ℝ) (step : ℕ),
    let Λ := phaseLaw D.frame h ξ history (step+1)
    let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame h ξ history (step+1)).1
    ∃ k : ℝ→Joint X→ℝ,
      (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
        (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p)) ∧
      Rough D height C Λ ν k ∧
      ∀ (_choice : D.ClockChoice) (Ipos : ℝ≥0∞) (ζ : Reduction D.p D.H) (v : ℝ→ℝ→Fin (M D.p h)→ℝ),
        (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→∑a,(v s p a)^2≤4) →
        (∫⁻s,∫⁻p,let q:=max 10 p
          let b:=column (height ▸ ζ : Reduction D.p (h+1)) s q
          ∫⁻y,cost C (v s q) b (k q) q y ∂observed Λ ζ s q height C
          ∂bracketMeasure D.L ∂survivalMeasure d step)≤amount D*bill D step Λ ν Ipos

set_option maxHeartbeats 1000000 in
theorem actual (D : Data d) (height : D.H=h+1) (i j : Clock D.p) (hi : i∈rootIndices D.p)
    (l : List (Clock D.p)) (hl : l.length+1≤h) (u : UBox) :
    let w := rayAt i l (Nat.le_of_succ_le hl)
    let r := fullSlots i hi (j::l) hl
    let hr := rows_nodup i hi (j::l) hl
    ∃ e : Tape X (l.length+1)≃Tape X (l.length+1),
      (∀ g₁ g₂ (z : Input D.p (h+1) d),
        e (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)=
          (obsTrace D.frame D.p1 g₁ g₂ i z l (Nat.le_of_succ_le hl),actualLocalReadout D.frame g₁ g₂ w u z)) ∧
      let C := fitted r hr e
      PathBounds D height C := by
  intro w r hr
  let ξ := Precision.ξ D.A D.k D.κ
  let ν := heatLaw (gibbs (scaledPotential D.U D.a)) 1
  obtain ⟨R,P,e,_,_,_,he,hei,_,hRead,hReg,hFirst,hPrice⟩ := V0806SignedChronologicalStack.actual D height i j hi l hl u
  let C := fitted r hr e
  have hC : ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm :=
    parallelChart_jets (r.pack (d:=d)) r.fill (pack_fill r hr) e he hei
  obtain ⟨K,hK⟩ := V0806SignedDensityFourth.paid
  refine ⟨e,hRead,hReg,V0806ChronologicalRegularity.densities D C hReg,
    ⟨K,hK D height i j hi l hl u e hRead⟩,hC.1,hC.2,?_⟩
  intro history step Λ hΛ
  let μ := gibbs (scaledPotential D.U D.a)
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable D.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le D.hk)) D.hsc D.hU.continuous D.x₀ D.hmode))
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw μ 1
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters D.hA (zero_le_one.trans D.hk) D.hku).2.1
  have hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤ :=
    V0806SignedHistoryFinite.actual D h hξ history step
  obtain ⟨k,hk⟩ := VisitStackAuxiliaryFixedLengthLikelihood.actual D.frame h hξ history step
  refine ⟨k,hk,rough_of_first D height r _ C hC.1 hC.2.continuous hFirst Λ ν hKL k hk,?_⟩
  intro choice Ipos ζ v hv
  have h0 : (0:ℝ)∈Icc (0:ℝ) (1/2) := by norm_num
  apply VisitStackAuxiliaryFixedLengthOmegaWPhysical.actual D height step h0 choice Λ ν hKL Ipos ζ C
    (hC.1.of_le (by norm_num)) hC.2.continuous k (fun p hp=>(hk p hp).1)
    (fun p hp=>(hk p hp).2.1) (fun p hp=>(hk p hp).2.2) v (amount D)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by finiteness))
  intro s hs p hp x y
  let z := readMark D (Λ.condKernel x) ζ s p y
  let a := v s p
  let G := commonPrice D.q D.a
  let S := weighted 0 (fun k=>markRow D 0 choice (Λ.condKernel x) x ζ s p k y)
  let raw := take height (x,y)
  have h := hPrice h0 choice 0 0 x z y a (stdOrthonormalBasis ℝ X)
  dsimp only at h
  have hOne : ENNReal.ofReal (‖displacement C a raw z‖^2)≤
      ENNReal.ofReal (2*G*(∑j,(a j)^2))*(((l.length+1+1:ℕ):ℝ≥0∞)*S) := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans h
    exact le_add_of_nonneg_right (hs_nonneg _ _)
  have hG : 0≤G := by dsimp [G,commonPrice]; have := D.pars.1; have := D.frame.q_pos; positivity
  have hq : 2*G*(∑j,(a j)^2)≤8*G := (mul_le_mul_of_nonneg_left (hv s hs p hp)
    (mul_nonneg (by norm_num) hG)).trans_eq (by ring)
  have hLen : l.length+1+1≤D.k+1 := by have : D.H≤D.k := Nat.div_le_self _ _; omega
  have hCard : ((l.length+1+1:ℕ):ℝ≥0∞)≤((D.k+1:ℕ):ℝ≥0∞) := by exact_mod_cast hLen
  exact hOne.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal hq) (mul_le_mul' hCard le_rfl)).trans_eq
    (mul_assoc _ _ _).symm)

#print axioms actual
#print axioms rough_of_first
end
end ColdStartV13.V0806SignedPathOmega

#assert_standard_axioms ColdStartV13.V0806SignedPathOmega.actual
