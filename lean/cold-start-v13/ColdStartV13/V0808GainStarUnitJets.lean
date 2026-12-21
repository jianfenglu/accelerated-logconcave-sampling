import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainNativeCanonicalSplit
import ColdStartV13.V0806FixedLengthRegularity
import ColdStartV13.V0808GainStarChartBinding
import ColdStartV13.V0806InitialAllDensityJets

/-! All-order jets on the actual unit-scale native gain source. This
supplies the single fixed density needed for all lower/upper precision
windows without introducing a fresh conditional density choice. -/
namespace ColdStartV13.V0808GainStarUnitJets
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ComparisonTableTree (Frame)
open VisitSubarrayCoordinates (spareCompletion spareCompletion_unit)
open V0808GainNativeSplitOrigin (unitRaw)
open VisitJointPhaseWhite VisitObservedPhaseWhite RelativeDeBruijn
open VisitComplementDensity (stdDensity)
open VisitAmbientGainPDE (raw)
open VisitStackPolynomialLogTransport (PolyJets)
open VisitTerminalAllNodeFiniteJets (FiniteJet clm chain)
open V0806InitialAllDensityJets (DensityJets)
open VisitStackPriceCalculus (Priced)
open VisitStackAuxiliaryFullLabels (M slot)
open VisitTerminalFullArrayPack (native)
open VisitTerminalAllNodeTape (B source)
open VisitNativeTraceRead (peek)
open VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient unshearAmbient factor inverse)
open V0808GainEndpointStarMaterial (StarMaterial)
open VisitFiniteGaussianProjection (TameRatio)
open private log_jets from ColdStartV13.V0806FixedLengthRegularity
open scoped ContDiff
noncomputable section
variable {d n rows h : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- Exact β=1, already reached by the old noisy phase. The equality
with the canonical split density may be enforced by positive Haar
uniqueness before any derivative is transported. -/
theorem unit (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (jstep : ℕ) (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1)
    (E : State d (n+1)≃State d (n+1)) (hJ : ∀k,FiniteJet k E ∧ FiniteJet k E.symm) :
    DensityJets (unitRaw ((phaseLaw F depth ξ hist (jstep+1)).map Prod.swap) η) E := by
  let Λ := phaseLaw F depth ξ hist (jstep+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ hist (jstep+1)).1
  have hOne : momentumObservedLaw Λ 1 (√(1-(1:ℝ)^2))=Λ := by
    rw [show √(1-(1:ℝ)^2)=0 by norm_num,momentumObservedLaw]
    have he : observeMomentum (E:=X) 1 0=Prod.fst := by funext z;simp [observeMomentum]
    rw [he,measurePreserving_fst.map_eq]
  obtain ⟨f,hf,hPos,hLog,hP⟩ := V0806FiniteInputLogJets.joint F depth hξ hist jstep
    (β:=1) zero_le_one le_rfl
  change (momentumObservedLaw Λ 1 (√(1-(1:ℝ)^2))).map (WithLp.toLp 2)=densityLaw volume f at hf
  rw [hOne] at hf
  have hF : ContDiff ℝ ω f := by
    rw [show f=(fun y=>Real.exp (Real.log (f y))) from funext (fun y=>(Real.exp_log (hPos y)).symm)]
    exact hLog.exp
  obtain ⟨g,hg,hC,hG,⟨D,hD,hRat⟩,B,c,A,e,hB,hc,hA,he,hUp,hLo⟩ :=
    show ∃ g : Joint X→ℝ, Λ.map (WithLp.toLp 2)=densityLaw volume g ∧ ContDiff ℝ 2 g ∧
      (∀y,0<g y) ∧ (∃ D>0,∀y,‖fderiv ℝ g y‖≤D*(1+‖y‖)*g y) ∧
      ∃ B c A e : ℝ,0<B ∧ 0<c ∧ 0<A ∧ 0<e ∧
        (∀y,g y≤B*Real.exp (-c*‖y‖^2)) ∧ (∀y,A*Real.exp (-e*‖y‖^2)≤g y) from by
    obtain ⟨hg,hC,hG,hRat,hTwo⟩ :=
      VisitObservedPhaseTwoSided.actual_observed_two_sided F depth hξ hist jstep (β:=1) zero_le_one le_rfl
    change (momentumObservedLaw Λ 1 (√(1-(1:ℝ)^2))).map (WithLp.toLp 2)=_ at hg
    rw [hOne] at hg
    exact ⟨_,hg,hC,hG,hRat,hTwo⟩
  have hSame : f=g := V0806InitialAllDensityJets.unique_density volume f g
    hF.continuous hC.continuous (fun y=>(hPos y).le) (fun y=>(hG y).le) (hf.symm.trans hg)
  subst g
  let b₀ := spareCompletion η
  let k₀ := fun y : Joint X=>f y/stdDensity y
  let μ := unitRaw (Λ.map Prod.swap) η
  have hQ := lift_isometry (d:=d) b₀ (spareCompletion_unit η hη)
  obtain ⟨hRaw,hRawC,hRawT⟩ := V0808GainNativeHaarOrigin.lift_phase Λ b₀ hQ f hf
    (hF.of_le (by simp)) hPos hB hc hA he hD hUp hLo hRat
  have hμ : μ=densityLaw (vol d (n+1)) (raw k₀ b₀) := by
    rw [show μ=unitRaw (Λ.map Prod.swap) η from rfl,V0808GainNativeHaarOrigin.unit_orientation]
    exact hRaw
  obtain ⟨s,hs,hsC,hsP⟩ := log_jets b₀ f k₀ hPos hLog hP (fun _=>rfl)
  have hE : ContDiff ℝ 3 E := (hJ 0).1.1.of_le (by simp)
  have hI : ContDiff ℝ 3 E.symm := (hJ 0).2.1.of_le (by simp)
  have hPr := VisitTerminalSameDensityTame.priced _ (hJ 2).1
  have hPi := VisitTerminalSameDensityTame.priced _ (hJ 2).2
  have hPush := V0806InitialDensityEnvelope.pushed μ E hE hI hPr hPi
    ⟨raw k₀ b₀,hμ,hRawC,hRawT⟩
  exact V0806InitialAllDensityJets.upgrade μ E hJ hPush
    ⟨s,hμ.trans (congrArg (densityLaw (vol d (n+1))) hs),hsC,hsP⟩

/-- The existing full bank all-order chart proof is transported by the
literal linear root shear. No new tree chart is selected. -/
theorem chart_jets (C : Data d) (H : C.H=h+1)
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hm : StarMaterial C H E c) :
    ∀k,FiniteJet k E ∧ FiniteJet k E.symm := by
  obtain ⟨E₀,rfl,_hC,_hE,_hI,hRows⟩ := hm
  intro k
  let E₁ := E₀.trans (shearPack (1/2))
  have hA : 90≤C.A := by have := C.hA;omega
  have hBank := VisitTerminalAllNodeFiniteJets.same_bank hA C.k16 rfl C.cut C.hk C.hsc C.hU
    C.hlip C.x₀ C.hmode h k E₁ (fun a b z=>by
      have hh := hRows a b z
      dsimp only at hh
      refine ⟨?_,hh.2.1,hh.2.2.2⟩
      change (E₀ (source a b z)).1.1+(1/2:ℝ) • (E₀ (source a b z)).1.2 =
        z.1.1+(1/2:ℝ) • (E₀ (source a b z)).1.2
      rw [hh.1])
  have hF := VisitTerminalNativeAllDensityJets.ambient E₁ hBank.1 hBank.2
  let U := unshearAmbient (p:=C.p) (h:=h) (d:=d) (1/2)
  let T := unshearAmbient (p:=C.p) (h:=h) (d:=d) (-(1/2:ℝ))
  have hE : (⇑(native E₀))=U ∘ ⇑(native E₁) := by
    funext y
    change native E₀ y=U (native E₁ y)
    rw [show (⇑(native E₁))=shearAmbient (1/2) ∘ ⇑(native E₀) from factor E₀ (1/2),Function.comp_apply]
    let z := native E₀ y
    change z=(z.1+(1/2:ℝ) • peek (slot none) z-(1/2:ℝ) • peek (slot none) z,z.2)
    rw [add_sub_cancel_right]
  have hI : (⇑(native E₀).symm)=⇑(native E₁).symm ∘ T := by
    funext y
    change (native E₀).symm y=(native E₁).symm (T y)
    rw [show (native E₁).symm (T y)=(native E₀).symm (U (T y)) from inverse E₀ (1/2) (T y)]
    have hUT : U (T y)=y := by
      change (y.1-(-(1/2:ℝ)) • peek (slot none) y-(1/2:ℝ) • peek (slot none) y,y.2)=y
      rw [neg_smul,sub_neg_eq_add,add_sub_cancel_right]
    rw [hUT]
  rw [hE,hI]
  exact ⟨chain hF.1 (clm k U),chain (clm k T) hF.2⟩

end
end ColdStartV13.V0808GainStarUnitJets
#assert_standard_axioms ColdStartV13.V0808GainStarUnitJets.unit
#assert_standard_axioms ColdStartV13.V0808GainStarUnitJets.chart_jets
#print axioms ColdStartV13.V0808GainStarUnitJets.unit
