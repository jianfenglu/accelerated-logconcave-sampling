import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalRootOnly
import ColdStartV13.V0808GainChronologicalRootFreshFee
import ColdStartV13.V0808GainChronologicalZeroLengthEnergy

/-! The pure original initial root (arbitrary controller clock, not just a
local ray) also has the exact s=0 fresh position fee. The conditional
root array read is zero and the observed root port is the genuine
Gaussian refresh of the original phase. -/
namespace ColdStartV13.V0808GainPureRootZeroLength
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (Slots peek)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitGrid (Cube time tilt)
open ColdStartV13.Quadrature (node)
open ColdStartV13.ComparisonTableTree (radius rootRadius)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N slot not_spare)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackActualReferenceProduct
open ColdStartV13.VisitStackBookSourceSmooth (rootLog)
open ColdStartV13.VisitStackLocalLagLift (mark)
open ColdStartV13.VisitStackPaidRiesz (rootPaid)
open ColdStartV13.VisitStackFullSourceLaw (rawLog)
open ColdStartV13.VisitStackOriginalWeightedScore (dx)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot (rootVec)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitCoefficientInitialNativeLag (Matches)
open ColdStartV13.VisitRootMomentumInverse (primitiveWeight)
open ColdStartV13.V0806NativeMarkedTape (Direct unique)
open ColdStartV13.V0808GainLiteralLocalAddress (box)
open ColdStartV13.V0808GainLiteralLocalBookAddress (LocalMaterial)
open ColdStartV13.V0808GainChronologicalAnchorRead (zero_length_off root_array_zero)
open ColdStartV13.V0808GainChronologicalRootIdentity (fibre)
open ColdStartV13.V0808GainChronologicalRootMark (rootMark)
open ColdStartV13.V0808GainChronologicalPositionSum (localSum)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.GibbsCurvature
open scoped ENNReal BigOperators RealInnerProductSpace ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "μC" C:max => gibbs (scaledPotential (Data.U C) (Data.a C))


open VisitController (firstRoot firstRoot_interior rootIndices)
open ClockScheduledTableAddresses (Root Prefix)
open V0808GainLiteralRootBook (RootMaterial)
open VisitRootMomentumInverse (primitiveWeight)
open ComparisonTableTree (rootRadius)

set_option maxHeartbeats 1500000 in
theorem energy_uniform :
    ∃ Amin : ℕ,∀ {h d : ℕ} (C : Data d),Amin≤C.A →
      ∀ (H : C.H=h+1) {t : ℝ} (_ht : t∈Icc (0:ℝ) (1/2))
        (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ),
      RootMaterial C E c t → Measurable E →
      ∀ (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ζ : Reduction C.p C.H) {q : ℝ} (_hq : 10≤q)
        (k : Joint (Space d)→ℝ) (_hk : ContDiff ℝ 2 k) (_hkP : ∀ y,0<k y),
      let b := column (H ▸ ζ : Reduction C.p (h+1)) 0 q
      let F := rawLog (μC C) (raw k b)
      let L := fun y=>Real.log (obs E (raw k b) y/ref (μC C) (1-t^2) (lift c).adjoint y)
      let Γ := observed Λ ζ 0 q H E
      let V := fun y=>dx (fderiv ℝ L y)-dx (fderiv ℝ F (E.symm y))
      Continuous V ∧
        (∫⁻ y,ENNReal.ofReal (‖V y‖^2) ∂Γ)≤ENNReal.ofReal ((Precision.ε₀ C.A C.k)^4) := by
  obtain ⟨Amin,hAmin⟩ := V0808GainChronologicalRootFreshFee.fixed_uniform
  refine ⟨Amin,?_⟩
  intro h d C hA H t ht E c hMat hE Λ _ ζ q hq k hk hkP b F L Γ V
  let μ := μC C
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
      C.hsc C.hU.continuous C.x₀ C.hmode))
  let j := slot (p:=C.p) (h:=h) none
  let i : Root C.p := ⟨firstRoot C.p,by
    unfold rootIndices
    exact List.mem_filter.mpr ⟨by simp,decide_eq_true (firstRoot_interior C.p1)⟩⟩
  let a : Prefix C.p C.H := ⟨⟨0,by have hh := C.k16; unfold Data.H; omega⟩,Fin.elim0⟩
  obtain ⟨K,hK,hRoot,hSplit⟩ := V0808GainChronologicalRootOnly.actual C E c hMat k hk hkP b
  have hV (y : State d (M C.p h)) : V y=K y false := by
    apply ext_inner_right ℝ
    intro z
    change ⟪dx (fderiv ℝ L y)-dx (fderiv ℝ F (E.symm y)),z⟫_ℝ=_
    rw [inner_sub_left]
    exact hSplit y z
  have hA90 : 90≤C.A := by have := C.hA; omega
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨θ,hθ,_,_,_,_⟩ := VisitFreshInitialLogPrices.actual_initial_prices hA90 C.k16 rfl C.cut
    C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv
  have hθ' : Matches C t θ := hθ
  let f := fun z : (Space d)×(Space d)=> z.2-∑ j,primitiveWeight C.p C.p1 (2*t) j •
    C.frame.force (rootRadius C.p j) (C.frame.rootSolve z.1 z.2 j)
  have hFibre (z : (Space d)×(Space d)) : θ z.1 z.2=f z := hθ' z.1 z.2
  have hMarks (y : State d (M C.p h)) :
      (∑ a : Bool,‖K y a‖^2)=‖rootVec C t θ ((E.symm y).1,readBlock j (E.symm y).2)
        (0:(Space d)→L[ℝ]ℝ)‖^2 := by
    let z := E.symm y
    let Q := (fderiv ℝ F z).comp ((Slots.root j).fill (d:=d))
    have hz : b j=0 := zero_length_off (H ▸ ζ : Reduction C.p (h+1)) q j (not_spare none)
    have hQ : Q.comp (inr ℝ (Space d) (Space d))=0 := root_array_zero μ k hk hkP b z j hz
    have hliteral := Direct.root (μ:=μ) t f θ (fun x z=>hFibre (x,z)) (z.1,peek j z) Q
    have hcanonical : Direct μ .root (.root t f) (z.1,peek j z) Q (K (E z)) := hRoot z
    have hIdent : (K (E z) : Bool → Space d) =
        rootPaid (mark (fun x => (θ x).toEquiv) (rootLog μ t θ) (z.1,peek j z)
          (Q.comp (inr ℝ (Space d) (Space d)))) := unique hcanonical hliteral
    rw [show E z=y from E.apply_symm_apply y,hQ] at hIdent
    rw [hIdent]
    exact V0808GainBookRootCoordinate.root C t θ (z.1,readBlock j z.2) 0
  have hRootMeas : Measurable (fun y : State d (M C.p h)=>
      ENNReal.ofReal (‖rootVec C t θ ((E.symm y).1,readBlock j (E.symm y).2)
        (0:(Space d)→L[ℝ]ℝ)‖^2)) := by
    have hF : Measurable (fun y : State d (M C.p h) =>
        ENNReal.ofReal (∑ a : Bool, ‖K y a‖^2)) :=
      (continuous_finsetSum _ (fun a _ => ((continuous_apply a).comp hK).norm.pow 2)).measurable.ennreal_ofReal
    exact (funext (fun y => congrArg ENNReal.ofReal (hMarks y))) ▸ hF
  have hFee := hAmin C hA i a ht hq Λ H ζ θ hθ' E hE hRootMeas
  refine ⟨by rw [funext hV]; exact (continuous_apply false).comp hK,?_⟩
  rw [show Precision.ε₀ C.A C.k=(base C)⁻¹ from Precision.ε₀_dyadic C.k16 rfl]
  calc
    _ ≤ ∫⁻ y,ENNReal.ofReal (‖rootVec C t θ ((E.symm y).1,readBlock j (E.symm y).2)
        (0:(Space d)→L[ℝ]ℝ)‖^2) ∂Γ := by
      apply lintegral_mono
      intro y
      apply ENNReal.ofReal_le_ofReal
      rw [hV y,←hMarks y]
      exact Finset.single_le_sum (fun a _=>sq_nonneg (‖K y a‖)) (Finset.mem_univ false)
    _ ≤ _ := hFee

theorem energy :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
      ∀ (H : C.H=h+1) {t : ℝ} (_ht : t∈Icc (0:ℝ) (1/2))
        (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ),
      RootMaterial C E c t → Measurable E →
      ∀ (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ζ : Reduction C.p C.H) {q : ℝ} (_hq : 10≤q)
        (k : Joint (Space d)→ℝ) (_hk : ContDiff ℝ 2 k) (_hkP : ∀ y,0<k y),
      let b := column (H ▸ ζ : Reduction C.p (h+1)) 0 q
      let F := rawLog (μC C) (raw k b)
      let L := fun y=>Real.log (obs E (raw k b) y/ref (μC C) (1-t^2) (lift c).adjoint y)
      let Γ := observed Λ ζ 0 q H E
      let V := fun y=>dx (fderiv ℝ L y)-dx (fderiv ℝ F (E.symm y))
      Continuous V ∧
        (∫⁻ y,ENNReal.ofReal (‖V y‖^2) ∂Γ)≤ENNReal.ofReal ((Precision.ε₀ C.A C.k)^4) := by
  obtain ⟨A,hA⟩ := energy_uniform
  exact ⟨A,fun C hC=>hA (h:=h) C hC⟩

end
end ColdStartV13.V0808GainPureRootZeroLength
#assert_standard_axioms ColdStartV13.V0808GainPureRootZeroLength.energy
#print axioms ColdStartV13.V0808GainPureRootZeroLength.energy

#assert_standard_axioms ColdStartV13.V0808GainPureRootZeroLength.energy_uniform
