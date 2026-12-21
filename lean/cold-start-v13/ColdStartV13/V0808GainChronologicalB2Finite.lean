import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalLengthB2
import ColdStartV13.V0808GainStarB2Finite
import ColdStartV13.V0808GainB2SelectedOmega
import ColdStartV13.VisitTerminalNativeOrigin
import ColdStartV13.V0808GainStockScoreChronological

/-! Finiteness at every admitted precision of the exact B2 on the
original chronological observation, not just almost everywhere under a window. -/
namespace ColdStartV13.V0808GainChronologicalB2Finite
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed take wide_integral)
open VisitStackAuxiliaryFixedLengthHstarPayoff (readMark markRow)
open VisitCoefficientWeightedTable (weighted weighted_mono)
open VisitCoefficientSplitArray (keep)
open VisitActualPathHessianPrice (pathRead path_potential_regular)
open V0808GainB2Pointwise (Certificate)
open V0808GainChronologicalSideFrames (radial testedVector)
open V0808GainChronologicalLengthB2 (high)
open V0808GainNativeWindowB2Charge (eq_cost)
open V0808GainStockScoreChronological (Admissible)
open private one_row from ColdStartV13.V0808GainStarB2Finite
open V0808GainB2IntegratedGeometry (spare cost)
open V0808GainB2WholeTable.Radius (physicalRadius bounds)
open VisitPhysicalDiagonalMark (scale)
open VisitActualMatrixAdjoint (std)
open VisitActualNativeMomentumEnergy (observedMark rawRead rawRead_meas)
open VisitActualPhaseMomentumL2 (score continuous_score phase_energy)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSparePhysical (precisionGain)
open VisitJointPhaseWhite (Joint)
open RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "Y" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d

theorem actual (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hPos : ∀y,(E y).1=y.1) (hCert : Certificate C H E)
    (hMove : ∀(y : S C) (v : X),E (y+atom (Fin.last (physicalCount C.p h+size C.p h)) v)=
      E y+atom (Fin.last (physicalCount C.p h+size C.p h)) v)
    {t τ : ℝ} (ht : t∈Icc 0 (1/2)) (hτ : τ^2≤1) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p C.H) (a : ℝ→Fin (Total C.p (h+1))→ℝ)
    (k : ℝ→Joint X→ℝ) (hK : Admissible Λ k) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (hv : ∑i,(testedVector C (a s) i)^2≤4) :
    (∫⁻y,high C H E ζ a k τ s p y ∂observed Λ ζ s p H E)≠⊤ := by
  have hk := hK p hp
  let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
  let v := testedVector C (a s)
  let P := ENNReal.ofReal (C.q⁻¹^100*C.a)
  let W := high C H E ζ a k τ s p
  let Z := fun y : S C=>ENNReal.ofReal (‖observedMark (k p) p b E y‖^2)
  let Q := weighted t (fun _ : C.Idx=>ENNReal.ofReal C.a)
  have hQ : Q≠⊤ := by
    classical
    unfold Q weighted
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top),
       ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have hPQ : P*Q≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ
  obtain ⟨hMW,hW⟩ := V0808GainB2SelectedOmega.exact_sample (std (I:=Fin d))
    C H E hE hI hPos hCert ht hτ u Λ ζ hs hp (k p) hk.1 hk.2.1 hk.2.2 v hv
  let R := (radial (h:=h) C).toContinuousLinearMap
  have hW' : W=cost std E R v b (k p) τ (spare C ζ s p) p :=
    funext (eq_cost E hE hI _ hMove R v b (k p) τ _ p)
  have mW : Measurable W := by rw [hW']; exact hMW
  let T := fun y=>rawRead b (E.symm y)
  let F := fun x : X×X=>ENNReal.ofReal (‖score (k p) p x‖^2)
  have hT : Measurable T := (rawRead_meas b).comp hI.continuous.measurable
  have hF : Measurable F := ((continuous_score (k p) hk.1 hk.2.1 p).norm.pow 2).measurable.ennreal_ofReal
  have hZF : Z=F∘T := by
    funext y
    change ENNReal.ofReal (‖(InnerProductSpace.toDual ℝ X).symm (score (k p) p (T y))‖^2)=_
    (rw [LinearIsometryEquiv.norm_map]; rfl)
  have mZ : Measurable Z := by rw [hZF]; exact hF.comp hT
  have hZpaid : (∫⁻ y,Z y ∂observed Λ ζ s p H E) ≤
      ENNReal.ofReal (3*p)*Data.excess Λ ν := by
    let Γ := observed Λ ζ s p H E
    have hMap : Γ.map T=momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2)) :=
      V0808GainRawHighPosition.original_map C H Λ ζ hs hp E hE.continuous hI.continuous
    calc
      _ = (∫⁻y,(F ∘ T) y ∂Γ) :=
        congrArg (fun g : S C → ℝ≥0∞ => ∫⁻y,g y ∂Γ) hZF
      _ = (∫⁻x,F x ∂Γ.map T) := (lintegral_map hF hT).symm
      _ ≤ _ := by
        rw [hMap]
        exact phase_energy Λ ν hKL hp (k p) hk.1 hk.2.1 hk.2.2
  have hRead := VisitStackAuxiliaryFixedLengthNativeMark.at_keep Λ C.p1 ζ H hs hp E
    (k p) hk.1 hk.2.1 hk.2.2
  have hCompare : (∫⁻ y,W y ∂observed Λ ζ s p H E)≤
      ∫⁻ y,(P*Q)*Z y ∂observed Λ ζ s p H E := by
    have mPZ : Measurable (fun y : S C => (P*Q)*Z y) := measurable_const.mul mZ
    rw [wide_integral Λ ζ s p H E hE.continuous.measurable W mW,
      wide_integral Λ ζ s p H E hE.continuous.measurable (fun y : S C => (P*Q)*Z y) mPZ]
    apply lintegral_mono_ae
    filter_upwards [hRead,hW] with x hx hWx
    apply lintegral_mono
    intro y
    rw [hW']
    refine (hWx y).trans ?_
    have hZ : Z (E (take H (x,y)))=ENNReal.ofReal (‖readMark C (Λ.condKernel x) ζ s p y‖^2) := by
      change ENNReal.ofReal (‖observedMark (k p) p b E (E (take H (x,y)))‖^2)=_
      rw [show observedMark (k p) p b E (E (take H (x,y)))=readMark C (Λ.condKernel x) ζ s p y from hx y]
    change P*(weighted t (fun j=>markRow C t u (Λ.condKernel x) x ζ s p j y))≤
      (P*Q)*Z (E (take H (x,y)))
    rw [mul_assoc P Q (Z (E (take H (x,y))))]
    refine mul_le_mul' le_rfl ?_
    calc
      _ ≤ weighted t (fun _ : C.Idx=>ENNReal.ofReal C.a*Z (E (take H (x,y)))) :=
        weighted_mono t (fun j : C.Idx=>markRow C t u (Λ.condKernel x) x ζ s p j y)
          (fun _ : C.Idx=>ENNReal.ofReal C.a*Z (E (take H (x,y))))
          (fun j=>by rw [hZ]; exact one_row C ht u (Λ.condKernel x) x ζ s p j y)
      _ = Q*Z (E (take H (x,y))) := by
        unfold Q weighted
        rw [add_mul,Finset.sum_mul,mul_assoc]
  rw [lintegral_const_mul' (P*Q) Z hPQ] at hCompare
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hPQ
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
    (hCompare.trans (mul_le_mul' le_rfl hZpaid))

end
end ColdStartV13.V0808GainChronologicalB2Finite
#assert_standard_axioms ColdStartV13.V0808GainChronologicalB2Finite.actual
