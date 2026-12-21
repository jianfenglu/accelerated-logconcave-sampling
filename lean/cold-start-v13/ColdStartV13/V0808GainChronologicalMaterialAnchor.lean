import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalFreshWord
import ColdStartV13.V0808GainChronologicalPositionSum
import ColdStartV13.V0808GainChronologicalRootIdentity
import ColdStartV13.V0808GainBookSelectedStep
import ColdStartV13.V0808GainBookCenter
import ColdStartV13.V0808GainLiteralLocalBookAddress
import ColdStartV13.V0806PhysicalHeatSplit

/-! Actual simultaneous root/local spatial read and fresh-price for
the original selected chronological E, not an abstract Word or an
independently selected comparison chart. -/
namespace ColdStartV13.V0808GainChronologicalMaterialAnchor
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace (Tape extend extend_jets)
open ColdStartV13.VisitStackScaledPath (Program center)
open ColdStartV13.VisitStackScaledReadRows (ReadIdx)
open ColdStartV13.VisitStackBookLagAssembly (Marked)
open ColdStartV13.VisitStackLocalReferenceFactor (pairDefect)
open ColdStartV13.VisitStackTapeLagRouting (centerTape centerTape_eq)
open ColdStartV13.VisitNativeTraceRead (Slots pack_fill peek)
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitTraceExtension (read_replace)
open ColdStartV13.VisitGrid (Clock Cube time tilt)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N slot)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.V0808GainPhysicalSlots (fullSlots rows_nodup atNode)
open ColdStartV13.V0808GainLiteralLocalAddress (box)
open ColdStartV13.V0808GainLiteralLocalBookAddress (LocalMaterial)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.V0808GainChronologicalFreshWord (LocalZero)
open ColdStartV13.V0808GainChronologicalLocalCost (localCost)
open ColdStartV13.V0808GainChronologicalPositionSum (localSum exact_split)
open ColdStartV13.V0808GainChronologicalRootMark
  (rootMark rootProgram rootPoint rootTag pack_root fill_root rootInject)
open private transport_covector from ColdStartV13.V0808GainChronologicalRootMark
open ColdStartV13.V0808GainChronologicalRootIdentity (fibre root_tag)
open ColdStartV13.V0806NativeMarkedTape (Direct)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitStackFullSourceLaw (fitted rawLog)
open ColdStartV13.VisitStackOriginalWeightedScore (dx)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.GibbsCurvature
open scoped BigOperators ENNReal ContDiff RealInnerProductSpace
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "μC" C:max => gibbs (scaledPotential (Data.U C) (Data.a C))

private theorem word_root (C : Data d) (i : Clock C.p) (μ : Measure X)
    {l : List (Clock C.p)} {R : Radii l.length} {P : Program X l.length}
    {c : Tape X l.length≃Tape X l.length} {j : Fin (l.length+1)→Tape X l.length→ℝ}
    (W : V0808GainBookTrueWord.Word C i μ h l R P c j) :
    rootProgram P=.root (ColdStartV13.Quadrature.node ((2^C.p)^2) i/2) (fibre C.frame C.p1 i) := by
  induction W with
  | nil f θ ht hθ hM hF hI =>
    have hFibre : f=fibre C.frame C.p1 i := by
      funext z
      rw [←hθ z]
      have hh := hM z.1 z.2
      rw [show 2*(ColdStartV13.Quadrature.node ((2^C.p)^2) i/2)=
        ColdStartV13.Quadrature.node ((2^C.p)^2) i by ring] at hh
      exact hh
    rw [rootProgram,hFibre]
  | append W k f θ hθ hM hF hI hParent ih =>
    exact ih

set_option linter.unusedVariables false in
theorem actual_uniform (target : ℕ) :
    ∃ Amin : ℕ, ∀ {h d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (H : C.H=h+1) (w : N C.p h) (u : C.ClockChoice) (node : Option (Cube C.p))
        (E : State d (M C.p h)≃State d (M C.p h)) (a : Fin (M C.p h)→ℝ),
      LocalMaterial C H w u node E a → Measurable E →
      ∀ (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ζ : Reduction C.p (h+1)) {s q : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q)
        (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z),
      let i := root C w
      let l := List.ofFn (branch C H w).2
      let τ := box C H w u node
      let r := radius C.q i.val l
      let g₁ := time C.p (C.q^2) τ.2.1
      let g₂ := tilt (C.q^2) C.L τ.2.2
      let ρ := r*noiseScale g₁ g₂
      let b := column ζ s q
      let F := rawLog (μC C) (raw k b)
      let L := fun y=>Real.log (obs E (raw k b) y/ref (μC C) (ρ^2) (lift a).adjoint y)
      let Γ := observed Λ ζ s q rfl E
      LocalZero C b →
      ∃ K : State d (M C.p h)→ReadIdx (l.length+1)→Space d, Continuous K ∧
        (∀ y : State d (M C.p h),
          let a₀ := slot (p:=C.p) (h:=h) none
          Direct (μC C) .root
            (.root (ColdStartV13.Quadrature.node ((2^C.p)^2) i.val/2) (fibre C.frame C.p1 i.val))
            (y.1,peek a₀ y) ((fderiv ℝ F y).comp ((Slots.root a₀).fill (d:=d)))
            (rootMark (K (E y)))) ∧
        (∀ (y : State d (M C.p h)) (z : Space d),
          ⟪dx (fderiv ℝ L y),z⟫_ℝ-⟪dx (fderiv ℝ F (E.symm y)),z⟫_ℝ=
            ⟪rootMark (K y) false,z⟫_ℝ+⟪localSum (K y),z⟫_ℝ) ∧
        localCost (fun j y=>K y j) Γ≤((l.length+1:ℕ):ℝ≥0∞)*
          ENNReal.ofReal ((base C)⁻¹^target) := by
  obtain ⟨A₁,hA₁⟩ := V0808GainChronologicalSelectedFresh.actual_uniform target
  obtain ⟨A₂,hA₂⟩ := V0808GainChronologicalFreshWord.sum_uniform target
  refine ⟨max A₁ A₂,?_⟩
  intro h d C hA H w u node E a hMat hE Λ _ ζ s q hs hq k hk hkP i l τ r g₁ g₂ ρ b F L Γ hZero
  obtain ⟨e,hEeq,hTape,hAff⟩ := hMat
  have hl : l.length<h := by
    change (List.ofFn (branch C H w).2).length<h
    rw [List.length_ofFn]
    exact w.property.1
  let slots := fullSlots i.val i.property (i.val::l) (Nat.succ_le_of_lt hl)
  let hSlots := rows_nodup i.val i.property (i.val::l) (Nat.succ_le_of_lt hl)
  have hEeq' : E=fitted slots hSlots e := hEeq
  let μ := μC C
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
      C.hsc C.hU.continuous C.x₀ C.hmode))
  obtain ⟨R,P,c,j,θ,hExt,hNative,hWord,hLit,hChart,hParent,hFit,hθ,hIθ,hc,hIc,hBook,hWeight,hWhole⟩ :=
    V0808GainBookSelectedStep.actual C i.val l τ e hTape μ
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let P₁ := Program.block P (r*g₁) (r*g₂) (fun y=>θ y.1 y.2)
  let R₁ := R.append r hr.1
  let j₁ : Fin (l.length+2)→Tape (Space d) (l.length+1)→ℝ :=
    Fin.snoc (fun v y=>j v y.1)
      (fun y=>pairDefect μ r g₁ g₂ (θ (center P y.1)) (center P y.1) y.2)
  have hCenter : ∀ y : State d (M C.p h),center P₁ (slots.pack y)=y.1+(lift a).adjoint y.2 :=
    V0808GainBookCenter.exact C i.val hLit (r*g₁) (r*g₂) (fun y=>θ y.1 y.2) slots
      (lift a).adjoint hAff
  have hCenterC : ContDiff ℝ 3 (center P) := by
    rw [←show (⇑(centerTape P))=center P from funext (centerTape_eq P)]
    exact (centerTape P).contDiff
  have he : ContDiff ℝ 3 e := by
    rw [hExt]
    exact (extend_jets c (center P) (fun x=>(θ x).toEquiv) hc hIc hCenterC hθ hIθ).1
  have hρ : 0<ρ :=
    (V0806PhysicalHeatSplit.signed C.frame.q_pos C.frame.q_ceil C.frame.L_floor C.p1
      i.val l τ.2.1 τ.2.2).2.1
  obtain ⟨K,hK,hRead⟩ := V0808GainChronologicalPositionMarks.actual hWhole hρ he
    slots hSlots (lift a).adjoint hCenter k hk hkP b
  have hRead' (y : State d (M C.p h)) :
      Marked μ R₁ P₁ e j₁ (slots.pack y)
        ((fderiv ℝ F (E.symm y)).comp slots.fill) (K y) ∧
      ∀ z : Space d,⟪dx (fderiv ℝ L y),z⟫_ℝ-⟪dx (fderiv ℝ F (E.symm y)),z⟫_ℝ=
        ∑ j,⟪K y j,ColdStartV13.VisitStackScaledReadRows.takeRead j
          (ColdStartV13.VisitStackScaledReadIdentity.scaleReads R₁
            (ColdStartV13.VisitStackTapeLagRouting.read P₁
              (ColdStartV13.VisitStackProgramRoutes.pack z 0)))⟫_ℝ := by
    simpa only [L,F,hEeq'] using hRead y
  let K₀ := fun y i=>K y (.inl i)
  have hK₀ : Continuous K₀ := by
    refine continuous_pi (fun j=>?_)
    exact (continuous_apply (Sum.inl j : ReadIdx (l.length+1))).comp hK
  have hMarked (z : State d (M C.p h)) : Marked μ R₁ P₁ (extend c (center P) (fun x=>(θ x).toEquiv)) j₁
      (slots.pack (E z)) ((fderiv ℝ F z).comp slots.fill) (K (E z)) := by
    have h := (hRead' (E z)).1
    rw [E.symm_apply_apply,hExt] at h
    exact h
  have hLeft z := V0808GainBookRestrict.left C i.val i.property i.val l hl μ R P c j hr.1
    (r*g₁) (r*g₂) θ (fun y=>θ y.1 y.2)
    (fun y=>ColdStartV13.VisitStackLocalReferenceFactor.pairDefect μ r g₁ g₂ (θ (center P y.1))
       (center P y.1) y.2)
    z (fderiv ℝ F z) (K (E z))
  have hEext : E=chart slots hSlots (extend c (center P) (fun x=>(θ x).toEquiv)) := by
    rw [hEeq',hExt]
    rfl
  have hL := hA₂ C ((le_max_right _ _).trans hA) H i.val i.property Λ ζ hs hq E hE k hk hkP
    hWord hl.le hZero K₀ hK₀ (fun z=>hLeft z (by rw [←hEext]; exact hMarked z))
  let w₀ := atNode i.val i.property l hl
  have hR := hA₁ C ((le_max_left _ _).trans hA) H i.val i.val i.property l hl τ θ hFit
    Λ ζ hs hq E hE k hk hkP R P c j₁ K hK (hZero w₀).1 (hZero w₀).2
    (fun z=>by rw [←hEext]; exact hMarked z)
  refine ⟨K,hK,?_,fun y z=>((hRead' y).2 z).trans (exact_split R₁ P₁ (K y) z),?_⟩
  · intro y a₀
    have hEChart (z : Tape (Space d) (l.length+1)) : e z=ColdStartV13.VisitStackScaledPath.chart P₁ z := by
      rw [hExt]
      change (c z.1,θ (center P (c z.1)) z.2)=
        (ColdStartV13.VisitStackScaledPath.chart P z.1,
          θ (center P (ColdStartV13.VisitStackScaledPath.chart P z.1)) z.2)
      rw [hChart]
    have hR := V0806NativeMarkedTape.direct (hRead' (E y)).1 hEChart
    have hN : slots.pack (E y)=e (slots.pack y) := by
      rw [hEeq']
      exact read_replace slots.pack slots.fill (pack_fill slots hSlots) e y
    rw [E.symm_apply_apply,hN,e.symm_apply_apply] at hR
    have hRoot := V0808GainChronologicalRootMark.cut hR
    have hP : rootProgram P₁=.root (ColdStartV13.Quadrature.node ((2^C.p)^2) i.val/2)
        (fibre C.frame C.p1 i.val) := word_root C i.val μ hWord
    have hTag : rootTag slots=a₀ := root_tag i.val i.property (i.val::l) (Nat.succ_le_of_lt hl)
    have hCov : ((fderiv ℝ F y).comp slots.fill).comp (rootInject (l.length+1))=
        (fderiv ℝ F y).comp ((Slots.root a₀).fill (d:=d)) := by
      apply ContinuousLinearMap.ext
      intro z
      have hz : slots.fill (rootInject (l.length+1) z)=(Slots.root a₀).fill z :=
        (fill_root slots z).trans (congrArg (fun j=>(Slots.root j).fill (d:=d) z) hTag)
      exact congrArg (fderiv ℝ F y) hz
    rw [hP,pack_root,hTag] at hRoot
    exact transport_covector hCov hRoot
  change localCost (fun j y=>K₀ y j) Γ+
    (∑ j : Option Bool,∫⁻ y,ENNReal.ofReal (‖K y (.inr j)‖^2) ∂Γ)≤_
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add hL hR

set_option linter.unusedVariables false in
theorem actual (target : ℕ) :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (H : C.H=h+1) (w : N C.p h) (u : C.ClockChoice) (node : Option (Cube C.p))
        (E : State d (M C.p h)≃State d (M C.p h)) (a : Fin (M C.p h)→ℝ),
      LocalMaterial C H w u node E a → Measurable E →
      ∀ (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ζ : Reduction C.p (h+1)) {s q : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q)
        (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z),
      let i := root C w
      let l := List.ofFn (branch C H w).2
      let τ := box C H w u node
      let r := radius C.q i.val l
      let g₁ := time C.p (C.q^2) τ.2.1
      let g₂ := tilt (C.q^2) C.L τ.2.2
      let ρ := r*noiseScale g₁ g₂
      let b := column ζ s q
      let F := rawLog (μC C) (raw k b)
      let L := fun y=>Real.log (obs E (raw k b) y/ref (μC C) (ρ^2) (lift a).adjoint y)
      let Γ := observed Λ ζ s q rfl E
      LocalZero C b →
      ∃ K : State d (M C.p h)→ReadIdx (l.length+1)→Space d, Continuous K ∧
        (∀ y : State d (M C.p h),
          let a₀ := slot (p:=C.p) (h:=h) none
          Direct (μC C) .root
            (.root (ColdStartV13.Quadrature.node ((2^C.p)^2) i.val/2) (fibre C.frame C.p1 i.val))
            (y.1,peek a₀ y) ((fderiv ℝ F y).comp ((Slots.root a₀).fill (d:=d)))
            (rootMark (K (E y)))) ∧
        (∀ (y : State d (M C.p h)) (z : Space d),
          ⟪dx (fderiv ℝ L y),z⟫_ℝ-⟪dx (fderiv ℝ F (E.symm y)),z⟫_ℝ=
            ⟪rootMark (K y) false,z⟫_ℝ+⟪localSum (K y),z⟫_ℝ) ∧
        localCost (fun j y=>K y j) Γ≤((l.length+1:ℕ):ℝ≥0∞)*
          ENNReal.ofReal ((base C)⁻¹^target) := by
  obtain ⟨A,hA⟩ := actual_uniform target
  exact ⟨A,fun C hC=>hA (h:=h) C hC⟩

end
end ColdStartV13.V0808GainChronologicalMaterialAnchor
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMaterialAnchor.actual
#print axioms ColdStartV13.V0808GainChronologicalMaterialAnchor.actual

#assert_standard_axioms ColdStartV13.V0808GainChronologicalMaterialAnchor.actual_uniform
