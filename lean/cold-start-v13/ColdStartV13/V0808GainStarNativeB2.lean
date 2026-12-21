import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainEndpointStarMaterial
import ColdStartV13.V0808GainB2SelectedOmega
import ColdStartV13.V0808GainMultiplierContraction
import ColdStartV13.V0808GainNativeHighCostSplit
import ColdStartV13.VisitStackAuxiliaryBPDeckFits
import ColdStartV13.V0808UniformGainColumn
import ColdStartV13.V0808GainUniformPhysicalTangent

/-! The complete-tree B2 deterministic test and upper-window operator
are evaluated on the same star, not on a fitted chronological
subchart in place of the whole observed array. -/
namespace ColdStartV13.V0808GainStarNativeB2
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitArrayConditioning VisitNativeAncestralDensity VisitNativeTraceRead
open VisitStackAuxiliaryFullLabels (M N slot)
open VisitTerminalAllNodeTape (B source)
open VisitTerminalFullArrayPack (native pack right_inv)
open VisitTerminalRealizeInput (draw realized)
open VisitLocalActualRayEnvelope (actualLocalReadout)
open VisitTerminalAllVisitChart (zeroGain)
open VisitContinuousReadoutGrowth (rootReadout)
open VisitTraceExtension (read_replace)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainNativeHighCostSplit (fixedMultiplier)
open V0808GainB2Pointwise (Certificate)
open V0808GainB2WholeTable.Radius (physicalRadius bounds)
open V0808GainB2IntegratedGeometry (cost spare)
open VisitStackAuxiliaryBPDeckFits (oneClock)
open VisitNativeAugmentedTest (intoN)
open VisitPhysicalDiagonalMark (scale)
open VisitActualMatrixAdjoint (std)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitLengthDensity (law)
open ClockSurvivalTablePrice (survivalMeasure)
open OuterTableColumns (bracketMeasure)
open VisitCoefficientOmegaPrice (bill)
open VisitSparePhysical (precisionGain)
open VisitJointPhaseWhite VisitObservedPhaseWhite RelativeDeBruijn
open V0808GainUniformPhysicalTangent (test test_mass)
open V0808UniformGainColumn (scaledReduction)
open scoped ContDiff ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d

theorem material (C : Data d) (H : C.H=h+1) (E : S C≃S C) (c : Fin (M C.p h)→ℝ)
    (hStar : StarMaterial C H E c) :
    ∃ E₀ : B C.p h d≃B C.p h d,E=native E₀ ∧ ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧
      (∀ y : S C,(E y).1=y.1) ∧
      (∀ y : S C,rootReadout C.frame 0 0 1 (draw 0 0 (pack C.p h d y))=
        y.1+(1/2:ℝ) • peek (slot none) (E y)) ∧
      (∀ (y : S C) (w : N C.p h),
        (peek (slot (some (.inl w))) (E y),peek (slot (some (.inr w))) (E y))=
          actualLocalReadout C.frame 0 0 w.val zeroGain (draw 0 0 (pack C.p h d y))) := by
  obtain ⟨E₀,rfl,_hc,he,hi,hRows⟩ := hStar
  obtain ⟨hE,hI,_,_,_⟩ := VisitTerminalFullArrayPack.actual E₀ he hi
  have hp (y : S C) : pack C.p h d (native E₀ y)=E₀ (source 0 0 (draw 0 0 (pack C.p h d y))) := by
    rw [show source 0 0 (draw 0 0 (pack C.p h d y))=pack C.p h d y from realized 0 0 _]
    exact read_replace _ _ (right_inv C.p h d) E₀ y
  refine ⟨E₀,rfl,hE,hI,?_,?_,?_⟩
  · intro y
    exact (congrArg (fun z : B C.p h d=>z.1.1) (hp y)).trans (hRows 0 0 (draw 0 0 (pack C.p h d y))).1
  · intro y
    have hP := congrArg (fun z : B C.p h d=>z.1.2) (hp y)
    change peek (slot none) (native E₀ y)=(E₀ (source 0 0 (draw 0 0 (pack C.p h d y)))).1.2 at hP
    rw [hP]
    exact (hRows 0 0 (draw 0 0 (pack C.p h d y))).2.2.1
  · intro y w
    exact (congrArg (fun z : B C.p h d=>z.2 w) (hp y)).trans
      ((hRows 0 0 (draw 0 0 (pack C.p h d y))).2.2.2 w)

/-- A full-tree certificate independent of the signed derivative and
the first high mark. It has the same interface as the existing two
finite-precision integration receivers. -/
theorem certificate (C : Data d) (H : C.H=h+1) (E : S C≃S C) (c : Fin (M C.p h)→ℝ)
    (hStar : StarMaterial C H E c) : Certificate C H E := by
  obtain ⟨E₀,rfl,hE,hI,hPos,hRoot,hLocal⟩ := material C H E c hStar
  intro t ht u x z a b hb I iI basis
  exact V0808GainB2ActualCompleteHS.actual C H E₀ hE hI hPos hRoot hLocal ht u x z a b hb basis

theorem contraction (C : Data d) (H : C.H=h+1) (E : S C≃S C) (c : Fin (M C.p h)→ℝ)
    (hStar : StarMaterial C H E c) (a : A C) (v : Fin (M C.p h)→ℝ) (hv : ∑i,(v i)^2≤4) :
    let R := (scale (d:=d) (physicalRadius C.q) (fun i=>(bounds C.frame i).1.ne')).toContinuousLinearMap
    ∀x,‖intoN (fixedMultiplier E R a v) x‖≤1 := by
  intro R
  obtain ⟨E₀,rfl,hE,_,hPos,hRoot,hLocal⟩ := material C H E c hStar
  have hq : 0<C.q := C.frame.q_pos
  have hA : 90≤C.A := by have := C.hA;omega
  have hq' : C.q≤1/2 := (ComparisonTableBounds.scheduled_row_inputs hA C.k16 rfl C.cut).2.2.1
  have hPow : C.a≤C.q^90 := by
    change C.q^C.A≤C.q^90
    exact pow_le_pow_of_le_one hq.le (hq'.trans (by norm_num)) hA
  have hSmall : 528482304*C.q⁻¹^12*C.a≤1/2 := calc
    _≤528482304*C.q⁻¹^12*C.q^90 := mul_le_mul_of_nonneg_left hPow (by positivity)
    _=528482304*C.q^78 := by
      rw [inv_pow,show 90=12+78 by norm_num,pow_add]
      field_simp
    _≤528482304*(1/2:ℝ)^78 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hq' 78) (by norm_num)
    _≤(1/2:ℝ) := by norm_num
  have hD := (V0808GainB2PreshearInverse.actual C H E₀ hPos hRoot hLocal).1
  exact V0808GainMultiplierContraction.actual (native E₀) (hE.differentiable (by norm_num))
    (physicalRadius C.q) (fun i=>(bounds C.frame i).1.ne')
    (fun i=>by rw [abs_of_pos (bounds C.frame i).1];exact (bounds C.frame i).2)
    a v hv (fun y=>(hD y).trans hSmall)

/-- Precisely the full-tree B2 cost of the auxiliary gain on the witness
already used by the lag and normalized signed derivative. The high
score identity in NativeHighCostSplit.actual uses this cost with τ=1. -/
theorem paid (C : Data d) (H : C.H=h+1) (E : S C≃S C) (c : Fin (M C.p h)→ℝ)
    (hStar : StarMaterial C H E c) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (Ipos : ℝ≥0∞) (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1)
    (k : ℝ→Joint X→ℝ)
    (hk : ∀ p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
        (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p)) :
    let ζθ : Reduction C.p C.H := H.symm ▸ scaledReduction ζ θ
    let R := (scale (d:=d) (physicalRadius C.q) (fun j=>(bounds C.frame j).1.ne')).toContinuousLinearMap
    let F := fun s p=>cost std E R (test ζ s) (column (H ▸ ζθ : Reduction C.p (h+1)) s p)
      (k p) 1 (spare C ζθ s p) p
    ((∫⁻ s,∫⁻ p,∫⁻ y,F s (max 10 p) y ∂observed Λ ζθ s (max 10 p) H E
      ∂bracketMeasure C.L ∂survivalMeasure d step) ≤ ENNReal.ofReal (C.q⁻¹^100*C.a)*bill C step Λ ν Ipos) ∧
    ((∫⁻ s,∫⁻ p,∫⁻ y,F s (max 10 p) y ∂observed Λ ζθ s (max 10 p) H E
      ∂bracketMeasure C.L ∂law d step) ≤
        V0808GainSquareBills.A C*ENNReal.ofReal C.a*V0808GainAvTail.bill C step Λ ν Ipos) := by
  intro ζθ R F
  obtain ⟨_,_,hE,hI,hPos,_,_⟩ := material C H E c hStar
  let V := fun (s _ : ℝ)=>test ζ s
  have hV (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (p : ℝ) (_hp : 10≤p) : ∑i,(V s p i)^2≤4 :=
    (test_mass C.p1 ζ s).trans ((pow_le_pow_left₀ hs.1 hs.2 2).trans (by norm_num))
  have hT : (1/2:ℝ)∈Icc 0 (1/2) := by norm_num
  have hτ : (1:ℝ)^2≤1 := by norm_num
  have hB : Certificate C H E := certificate C H E c hStar
  exact ⟨V0808GainB2SelectedOmega.survival std C H E hE hI hPos hB step hT hτ (oneClock C)
    Λ ν hKL Ipos ζθ k (fun p hp=>(hk p hp).1) (fun p hp=>(hk p hp).2.1)
    (fun p hp=>(hk p hp).2.2) V hV,
    V0808GainB2SelectedAv.sampled std C H E hE hI hPos hB step hT hτ (oneClock C)
    Λ ν hKL Ipos ζθ k (fun p hp=>(hk p hp).1) (fun p hp=>(hk p hp).2.1)
    (fun p hp=>(hk p hp).2.2) V hV⟩

end
end ColdStartV13.V0808GainStarNativeB2
#assert_standard_axioms ColdStartV13.V0808GainStarNativeB2.material
#assert_standard_axioms ColdStartV13.V0808GainStarNativeB2.certificate
#assert_standard_axioms ColdStartV13.V0808GainStarNativeB2.contraction
#assert_standard_axioms ColdStartV13.V0808GainStarNativeB2.paid
#print axioms ColdStartV13.V0808GainStarNativeB2.paid
