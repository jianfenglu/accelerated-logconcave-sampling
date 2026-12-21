import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalMaterialAnchor
import ColdStartV13.V0808GainChronologicalLocalCap
import ColdStartV13.V0808GainChronologicalRootOnly
import ColdStartV13.V0808GainChronologicalPairTransfer
import ColdStartV13.V0808GainChronologicalActualBracket

/-! At zero uniform local weights, arbitrary sampled positive length is
retained. The chronological and root chart scores differ only by the
same paid local marks after pulling back to the same original raw sample. -/
namespace ColdStartV13.V0808GainChronologicalZeroReductionEnergy

open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.V0808GainLiteralLocalAddress (box)
open ColdStartV13.V0808GainLiteralLocalBookAddress (LocalMaterial)
open ColdStartV13.V0808GainLiteralRootBook (RootMaterial)
open ColdStartV13.VisitGrid (Cube time tilt)
open ColdStartV13.Quadrature (node)
open ColdStartV13.ComparisonTableTree (radius)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitStackOriginalWeightedScore (dx)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitStackFullSourceLaw (rawLog)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808UniformGainColumn (scaledReduction)
open ColdStartV13.V0808GainChronologicalAnchorRead (zeroReduction)
open ColdStartV13.V0808GainChronologicalPositionSum (localSum)
open ColdStartV13.V0808GainChronologicalRootMark (rootMark)
open ColdStartV13.V0808GainChronologicalRootIdentity (fibre)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.GibbsCurvature
open scoped ENNReal RealInnerProductSpace ContDiff BigOperators
noncomputable section

variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "μC" C:max => gibbs (scaledPotential (Data.U C) (Data.a C))

/-- No measurable choice of marked proof is needed: the integrand reads
the physical position scores on the two original charts. -/
def difference (C : Data d) (E R : S C≃S C) (c c₀ : Fin (M C.p h)→ℝ)
    (ρ t : ℝ) (k : Joint X→ℝ) (b : Fin (M C.p h)→ℝ) (y : S C) : X :=
  let L := fun z=>Real.log (obs E (raw k b) z/ref (μC C) (ρ^2) (lift c).adjoint z)
  let L₀ := fun z=>Real.log (obs R (raw k b) z/ref (μC C) (1-t^2) (lift c₀).adjoint z)
  dx (fderiv ℝ L y)-dx (fderiv ℝ L₀ (R (E.symm y)))

set_option maxHeartbeats 1500000 in
theorem actual_uniform :
    ∃ Amin : ℕ,∀ {h d : ℕ} (C : Data d),Amin≤C.A →
      ∀ (H : C.H=h+1) (w : N C.p h) (u : C.ClockChoice) (j : Option (Cube C.p))
        (E R : State d (M C.p h)≃State d (M C.p h)) (c c₀ : Fin (M C.p h)→ℝ),
      LocalMaterial C H w u j E c → Measurable E →
      RootMaterial C R c₀ (node ((2^C.p)^2) (root C w).val/2) →
      ∀ (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ζ : Reduction C.p (h+1)) {s q : ℝ} (_hs : s∈Icc (0:ℝ) (1/16)) (_hq : 10≤q)
        (k : Joint (Space d)→ℝ) (_hk : ContDiff ℝ 2 k) (_hkP : ∀ y,0<k y),
      let i := root C w
      let l := List.ofFn (branch C H w).2
      let τ := box C H w u j
      let t := node ((2^C.p)^2) i.val/2
      let ρ := radius C.q i.val l*
        noiseScale (time C.p (C.q^2) τ.2.1) (tilt (C.q^2) C.L τ.2.2)
      let ζ₀ := scaledReduction ζ zeroReduction
      let b := column ζ₀ s q
      let Γ := observed Λ ζ₀ s q rfl E
      let V := difference C E R c c₀ ρ t k b
      Continuous V ∧
        (∫⁻ y,ENNReal.ofReal (‖V y‖^2) ∂Γ)≤ENNReal.ofReal ((Precision.ε₀ C.A C.k)^4) := by
  obtain ⟨A,hA⟩ := V0808GainChronologicalMaterialAnchor.actual_uniform 8
  refine ⟨A,?_⟩
  intro h d C hMin H w u j E R c c₀ hMat hE hR Λ _ ζ s q hs hq k hk hkP i l τ t ρ ζ₀ b Γ V
  have hZero := V0808GainChronologicalFreshWord.zero_reduction C ζ hs hq
  obtain ⟨K,hK,hRoot,hSplit,hLocal⟩ := hA C hMin H w u j E c hMat hE
    Λ ζ₀ hs hq k hk hkP hZero
  obtain ⟨K₀,_,hRoot₀,hSplit₀⟩ := V0808GainChronologicalRootOnly.actual C R c₀ hR k hk hkP b
  have hClock : 2*t=node ((2^C.p)^2) i.val := by dsimp only [t]; ring

  let fibre₀ := fun z : Space d×Space d=>z.2-∑ j,VisitRootMomentumInverse.primitiveWeight C.p C.p1 (2*t) j •
    C.frame.force (ComparisonTableTree.rootRadius C.p j) (C.frame.rootSolve z.1 z.2 j)
  have hFibre : fibre₀=fibre C.frame C.p1 i.val := by
    funext z
    dsimp only [fibre₀,fibre]
    rw [hClock]
  let F := rawLog (μC C) (raw k b)
  let L := fun z=>Real.log (obs E (raw k b) z/ref (μC C) (ρ^2) (lift c).adjoint z)
  let L₀ := fun z=>Real.log (obs R (raw k b) z/ref (μC C) (1-t^2) (lift c₀).adjoint z)
  let B := fun y : State d (M C.p h)=>localSum (K y)
  have hV (y : State d (M C.p h)) : V y=B y := by
    apply ext_inner_right ℝ
    intro z
    let x := E.symm y
    have hx := E.apply_symm_apply y
    have h₁ := hSplit y z
    change ⟪dx (fderiv ℝ L y),z⟫_ℝ-⟪dx (fderiv ℝ F x),z⟫_ℝ=
      ⟪rootMark (K y) false,z⟫_ℝ+⟪B y,z⟫_ℝ at h₁
    have h₂ := hSplit₀ (R x) z
    change ⟪dx (fderiv ℝ L₀ (R x)),z⟫_ℝ-⟪dx (fderiv ℝ F (R.symm (R x))),z⟫_ℝ=
      ⟪K₀ (R x) false,z⟫_ℝ at h₂
    rw [R.symm_apply_apply] at h₂
    have hR₀ := hRoot₀ x
    change V0806NativeMarkedTape.Direct (μC C) .root
      (.root t fibre₀) _ _ (K₀ (R x)) at hR₀
    rw [hFibre] at hR₀
    have he := V0806NativeMarkedTape.unique (hRoot x) hR₀
    change rootMark (K (E x))=K₀ (R x) at he
    have he' : rootMark (K y) false=K₀ (R x) false :=
      (congrArg (fun v=>rootMark (K v) false) hx).symm.trans (congrFun he false)
    rw [he'] at h₁
    change ⟪dx (fderiv ℝ L y)-dx (fderiv ℝ L₀ (R x)),z⟫_ℝ=⟪B y,z⟫_ℝ
    rw [inner_sub_left]
    linarith only [h₁,h₂]
  rw [show V=B from funext hV]
  refine ⟨?_,?_⟩
  · simp_rw [B,V0808GainChronologicalLocalMoment.vector_eq]
    exact continuous_finsetSum _ (fun a _=>(continuous_apply _).comp hK)
  · have hn : l.length+1≤C.H := by
      change (List.ofFn (branch C H w).2).length+1≤C.H
      rw [List.length_ofFn]
      exact (Nat.succ_le_succ (Nat.le_of_lt w.property.1)).trans_eq H.symm
    exact V0808GainChronologicalLocalCap.actual C i (branch C H w) hn Γ
      (fun j y=>K y j) (fun j=>((continuous_apply j).comp hK).measurable) hLocal

theorem actual :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
      ∀ (H : C.H=h+1) (w : N C.p h) (u : C.ClockChoice) (j : Option (Cube C.p))
        (E R : State d (M C.p h)≃State d (M C.p h)) (c c₀ : Fin (M C.p h)→ℝ),
      LocalMaterial C H w u j E c → Measurable E →
      RootMaterial C R c₀ (node ((2^C.p)^2) (root C w).val/2) →
      ∀ (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ζ : Reduction C.p (h+1)) {s q : ℝ} (_hs : s∈Icc (0:ℝ) (1/16)) (_hq : 10≤q)
        (k : Joint (Space d)→ℝ) (_hk : ContDiff ℝ 2 k) (_hkP : ∀ y,0<k y),
      let i := root C w
      let l := List.ofFn (branch C H w).2
      let τ := box C H w u j
      let t := node ((2^C.p)^2) i.val/2
      let ρ := radius C.q i.val l*
        noiseScale (time C.p (C.q^2) τ.2.1) (tilt (C.q^2) C.L τ.2.2)
      let ζ₀ := scaledReduction ζ zeroReduction
      let b := column ζ₀ s q
      let Γ := observed Λ ζ₀ s q rfl E
      let V := difference C E R c c₀ ρ t k b
      Continuous V ∧
        (∫⁻ y,ENNReal.ofReal (‖V y‖^2) ∂Γ)≤ENNReal.ofReal ((Precision.ε₀ C.A C.k)^4) := by
  obtain ⟨A,hA⟩ := actual_uniform
  exact ⟨A,fun C hC=>hA (h:=h) C hC⟩

end
end ColdStartV13.V0808GainChronologicalZeroReductionEnergy
#assert_standard_axioms ColdStartV13.V0808GainChronologicalZeroReductionEnergy.actual

#assert_standard_axioms ColdStartV13.V0808GainChronologicalZeroReductionEnergy.actual_uniform
