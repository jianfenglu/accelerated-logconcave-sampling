import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalFreshLaw
import ColdStartV13.V0808GainGridThinFreshENN
import ColdStartV13.VisitStackScaledPath
import ColdStartV13.VisitStackAuxiliaryFreshConsumer

/-! Price one genuine fresh append in an unchanged chronological fit.
The source mark and both compact physical addresses are retained under
the old fixed-s/p law. The theorem accepts the literal prefix of the
selected Book and never constructs a new observed chart. -/
namespace ColdStartV13.V0808GainChronologicalFreshFee
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitNativeTraceRead (Slots)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitCoefficientFreshRefresh (refresh refresh_read refresh_other)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackScaledPath (Program center)
open ColdStartV13.VisitStackPaidRiesz (pairPaid)
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitGrid
open ColdStartV13.GibbsCurvature (gibbs scaledPotential)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitStackAuxiliaryFreshConsumer (sourceScore)
open ColdStartV13.V0808GainChronologicalFreshLaw (compact_refresh pack_refresh)
open scoped BigOperators ENNReal
noncomputable section

variable {d h : ℕ}

theorem fixed_uniform (target : ℕ) :
    ∃ Amin : ℕ, ∀ {h d n : ℕ} (C : Data d), Amin≤C.A →
      ∀(i : Root C.p) (a : Prefix C.p C.H) (u : Times)
        (θ : Space d→(Space d×Space d)≃ᵐ(Space d×Space d)),
      let r := radius C.q i.val (List.ofFn a.2)
      let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
      (∀ x z,θ x z=z+correction C.frame hr.1 hr.2 u x z) →
      ∀ (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ζ : Reduction C.p (h+1)) {s q : ℝ} (_hs : s∈Icc (0:ℝ) (1/16)) (_hq : 10≤q)
        (E : State d (M C.p h)≃State d (M C.p h)) (_hE : Measurable E)
        (P : Program (Space d) n) (e₀ : Tape (Space d) n≃Tape (Space d) n)
        (R : Slots (M C.p h) n) (W G : Fin (M C.p h))
        (_hWG : W≠G) (_hW : W∉R.rows) (_hG : G∉R.rows)
        (_hzW : column ζ s q W=0) (_hzG : column ζ s q G=0),
      let μ := gibbs (scaledPotential C.U C.a)
      let g₁ := time C.p (C.q^2) u.2.1
      let g₂ := tilt (C.q^2) C.L u.2.2
      let F : State d (M C.p h)→ℝ≥0∞ := fun y=>
        let x := E.symm y
        let z := (center P (e₀ (R.pack x)),readBlock W x.2, readBlock G x.2)
        ENNReal.ofReal (∑ j : Option Bool,‖pairPaid r (sourceScore μ r g₁ g₂ θ z) j‖^2)
      Measurable F →
      (∫⁻ y,F y ∂observed Λ ζ s q rfl E)≤ENNReal.ofReal ((base C)⁻¹^target) := by
  obtain ⟨Amin,hFresh⟩ := V0808GainGridThinFreshENN.actual target
  refine ⟨Amin,?_⟩
  intro h d n C hA i a u θ r hr hθ Λ _ ζ s q hs hq E hE P e₀ R W G hWG hW hG hzW hzG
    μ g₁ g₂ F hF
  let K := ENNReal.ofReal ((base C)⁻¹^target)
  let inner (x : Space d) : Measure (ArraySpace (M C.p h) d) :=
    (ColdStartV13.VisitRetainedArrayBayes.sourceRetainedJoint (Λ.condKernel x)
      (lift (column ζ s q)) (ColdStartV13.VisitSparePhysical.precisionGain q)).fst
  have hObserve : (∫⁻ y,F y ∂observed Λ ζ s q rfl E)=
      ∫⁻ x : Space d,∫⁻ y,∫⁻ w : Space d,∫⁻ g : Space d,F (E (x,refresh G g (refresh W w y)))
        ∂stdGaussian (Space d) ∂stdGaussian (Space d) ∂inner x ∂Λ.fst :=
    compact_refresh Λ C.p1 ζ hs hq E hE W G hzW hzG F hF
  refine hObserve.le.trans ?_
  calc
    _ ≤ (∫⁻ _ : Space d,K ∂Λ.fst) := lintegral_mono ?_
    _ = K := by rw [lintegral_const,measure_univ,mul_one]
  intro x
  let : IsProbabilityMeasure (inner x) := by
    dsimp [inner]
    infer_instance
  calc
    _ ≤ (∫⁻ _ : ArraySpace (M C.p h) d,K ∂inner x) := lintegral_mono ?_
    _ = K := by rw [lintegral_const,measure_univ,mul_one]
  intro y
  let α := center P (e₀ (R.pack (x,y)))
  let f : Space d×Space d→ℝ≥0∞ := fun z=>F (E (x,refresh G z.2 (refresh W z.1 y)))
  have hf : Measurable f := by
    have mW : Measurable (fun z : Space d×Space d=>refresh W z.1 y) :=
      (V0808GainChronologicalFreshLaw.refresh_measurable W).comp
        (show Measurable (fun z : Space d×Space d=>(y,z.1)) from
          measurable_const.prodMk measurable_fst)
    have mWG : Measurable (fun z : Space d×Space d=>refresh G z.2 (refresh W z.1 y)) :=
      (V0808GainChronologicalFreshLaw.refresh_measurable G).comp (mW.prodMk measurable_snd)
    exact hF.comp (hE.comp (measurable_const.prodMk mWG))
  change (∫⁻ w,∫⁻ g,f (w,g) ∂stdGaussian (Space d) ∂stdGaussian (Space d))≤K
  rw [←lintegral_prod f hf.aemeasurable]
  have he (z : Space d×Space d) : f z=ENNReal.ofReal
      (∑ j : Option Bool,‖pairPaid r (sourceScore μ r g₁ g₂ θ (α,z)) j‖^2) := by
    change F (E (x,refresh G z.2 (refresh W z.1 y)))=_
    simp only [F,Equiv.symm_apply_apply]
    rw [pack_refresh R G hG,pack_refresh R W hW,
      refresh_other G W hWG,refresh_read W,refresh_read G]
  simp_rw [he]
  exact hFresh C hA i a u θ hθ α

theorem fixed (target : ℕ) :
    ∃ Amin : ℕ, ∀ {d n : ℕ} (C : Data d), Amin≤C.A →
      ∀(i : Root C.p) (a : Prefix C.p C.H) (u : Times)
        (θ : Space d→(Space d×Space d)≃ᵐ(Space d×Space d)),
      let r := radius C.q i.val (List.ofFn a.2)
      let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
      (∀ x z,θ x z=z+correction C.frame hr.1 hr.2 u x z) →
      ∀ (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ζ : Reduction C.p (h+1)) {s q : ℝ} (_hs : s∈Icc (0:ℝ) (1/16)) (_hq : 10≤q)
        (E : State d (M C.p h)≃State d (M C.p h)) (_hE : Measurable E)
        (P : Program (Space d) n) (e₀ : Tape (Space d) n≃Tape (Space d) n)
        (R : Slots (M C.p h) n) (W G : Fin (M C.p h))
        (_hWG : W≠G) (_hW : W∉R.rows) (_hG : G∉R.rows)
        (_hzW : column ζ s q W=0) (_hzG : column ζ s q G=0),
      let μ := gibbs (scaledPotential C.U C.a)
      let g₁ := time C.p (C.q^2) u.2.1
      let g₂ := tilt (C.q^2) C.L u.2.2
      let F : State d (M C.p h)→ℝ≥0∞ := fun y=>
        let x := E.symm y
        let z := (center P (e₀ (R.pack x)),readBlock W x.2, readBlock G x.2)
        ENNReal.ofReal (∑ j : Option Bool,‖pairPaid r (sourceScore μ r g₁ g₂ θ z) j‖^2)
      Measurable F →
      (∫⁻ y,F y ∂observed Λ ζ s q rfl E)≤ENNReal.ofReal ((base C)⁻¹^target) := by
  obtain ⟨A,hA⟩ := fixed_uniform target
  exact ⟨A,fun C hC=>hA (h:=h) C hC⟩

end
end ColdStartV13.V0808GainChronologicalFreshFee
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFreshFee.fixed
#print axioms ColdStartV13.V0808GainChronologicalFreshFee.fixed

#assert_standard_axioms ColdStartV13.V0808GainChronologicalFreshFee.fixed_uniform
