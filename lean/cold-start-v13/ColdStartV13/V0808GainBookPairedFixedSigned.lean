import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainBookPairedHilbertPoint
import ColdStartV13.V0808GainBookTrueWordPay
import ColdStartV13.V0808GainBookSignedRightSlot
import ColdStartV13.V0808GainBookTariffScale

/-! Exact original same-Book paired position-defect/array payment.
Change only the terminal readout to keep its nonnegative position
square. Selected rows, clocks, original measured law and tariffs are
identical to the scalar lag proof. -/
namespace ColdStartV13.V0808GainBookPairedFixedSigned
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTriangularTrace (Tape extend tape_extend_jets)
open ColdStartV13.VisitStackScaledPath (Program center weightsOk)
open ColdStartV13.VisitStackScaleConjugacy (Radii scaled)
open ColdStartV13.VisitStackNativeFibreChart (center_smooth)
open ColdStartV13.VisitStackScaledReadRows (ReadIdx)
open ColdStartV13.VisitStackActualReferenceProduct (Book)
open ColdStartV13.VisitStackLocalReferenceFactor (pairDefect)
open ColdStartV13.VisitStackFullSourceLaw (fitted rawLog)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitNativeChronologicalBridge (assignedRadius assignedRadius_pos)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitGrid (Clock Cube)
open ColdStartV13.VisitController (rootIndices)
open ColdStartV13.VisitAncestralStack (rawTrace rawCenter)
open ColdStartV13.ComparisonPhysicalDraws (Input)
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitStackConditionalReference (heat)
open ColdStartV13.VisitStackScheduledReference (local_noise_scale)
open ColdStartV13.VisitShift (radial)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitActualAngularMixed (Z)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitNativeArrayBilinear (G)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential scaled_integrable gibbs_integrable_of_mode gibbs_probability)
open ColdStartV13.V0808GainPhysicalSlots (fullSlots rows_nodup atNode)
open ColdStartV13.V0808GainGridWideMark (energy pairG₁ pairG₂ pair_disk pairTimes)
open ColdStartV13.V0808GainGridRefreshAnchor (zeroTime)
open ColdStartV13.V0808GainBookTrueWord (Word)
open ColdStartV13.V0808GainBookTrueWordPay (τ)
open ColdStartV13.V0808GainBookTrueBank (S)
open ColdStartV13.VisitStackFullSourceLaw (rawLog)
open ColdStartV13.VisitStackOriginalWeightedScore (dx)
open scoped ENNReal BigOperators ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "T" => Tape X
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
private def paidPrior (C : Data d) : Measure X := gibbs (scaledPotential C.U C.a)

theorem actual (C : Data d) (H : C.H=h+1) (hh : h≤C.k)
    (i v : Clock C.p) (hi : i∈rootIndices C.p) (l : List (Clock C.p)) (hl : l.length<h)
    (node : Cube C.p) (u : Icc (0:ℝ) 1)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ a,0<k a)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k)
    (R : Radii l.length) (P : Program X l.length) (c : T l.length≃T l.length)
    (j : Fin (l.length+1)→T l.length→ℝ) (W : Word C i (paidPrior C) h l R P c j)
    (hC : ContDiff ℝ 3 c) (hCi : ContDiff ℝ 3 c.symm)
    (hParent : ∀ z : Input C.p (h+1) d,center P (c (rawTrace 0 0 i z l))=rawCenter C.frame 0 0 i l z)
    (θ : X→B≃ᵐB) (hF : ContDiff ℝ 3 (fun z : X×B=>θ z.1 z.2))
    (hI : ContDiff ℝ 3 (fun z : X×B=>(θ z.1).symm z.2)) :
    let r := radius C.q i l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i l
    (∀ x z,θ x z=z+correction C.frame hr.1 hr.2 (pairTimes (zeroTime u) (some node)) x z) →
    let g₁ := pairG₁ C.q (some node)
    let g₂ := pairG₂ C.q C.L (some node)
    let R' := R.append r hr.1
    let P' := Program.block P (r*g₁) (r*g₂) (fun z=>θ z.1 z.2)
    weightsOk (scaled R' P') →
    let e := extend c (center P) (fun x=>(θ x).toEquiv)
    let r₀ := fullSlots i hi (v::l) (Nat.succ_le_of_lt hl)
    let hR₀ := rows_nodup i hi (v::l) (Nat.succ_le_of_lt hl)
    ∀ (D : (A C)→L[ℝ]X) (_ : ∀ y : State d (M C.p h),center P' (r₀.pack y)=y.1+D y.2),
    let E := fitted r₀ hR₀ e
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    let ρ := r*noiseScale g₁ g₂
    let L := fun y=>Real.log (ColdStartV13.VisitChartContinuity.obs E (raw k b) y/ref (paidPrior C) (ρ^2) D y)
    let Δ := scale (d:=d) (assignedRadius r₀ R') (fun i=>(assignedRadius_pos r₀ R' i).ne')
    let Γ := observed Λ ζ s p H E
    let cl := V0808GainBookAncestorClock.choice C l
    let w := atNode i hi l hl
    (∫⁻ y,ENNReal.ofReal (‖dx (fderiv ℝ L y-fderiv ℝ (rawLog (paidPrior C) (raw k b)) (E.symm y))‖^2+
        ‖Δ.symm (G L y-lift b (Z k b E y))‖^2) ∂Γ)≤
      ENNReal.ofReal (C.q⁻¹^11)*
        (S C H cl (τ C i) Λ ζ s p+
          ∫⁻ x,energy C (root C w) (branch C H w) Λ ζ (some node) (zeroTime u) θ 1 s x p∂Λ.fst) := by
  intro r hr hθ g₁ g₂ R' P' hW e r₀ hR₀ D hD E b ρ L Δ Γ cl w
  let μ := paidPrior C
  let : IsProbabilityMeasure μ :=
    gibbs_probability (scaled_integrable C.pars.1
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
        C.hsc C.hU.continuous C.x₀ C.hmode))
  let j' : Fin ((l.length+1)+1)→T (l.length+1)→ℝ :=
    Fin.snoc (α := fun _ : Fin ((l.length+1)+1) => T (l.length+1)→ℝ)
      (fun a (z : T (l.length+1))=>j a z.1)
      (fun z : T (l.length+1)=>pairDefect μ r g₁ g₂ (θ (center P z.1)) (center P z.1) z.2)
  have hg : g₁^2+g₂^2<1 := pair_disk C (some node)
  let hBook : Book μ R' P' ρ e j' :=
    .append (V0808GainBookTrueWord.as_book C i μ W) hCi hr.1 g₁ g₂ hg
      (fun z=>θ z.1 z.2) θ (fun _=>rfl) hF hI
  have he := tape_extend_jets c (center P) (fun x=>(θ x).toEquiv) hC hCi (center_smooth P) hF hI
  have hρ : 0<ρ := by
    change 0<r*noiseScale g₁ g₂
    rw [local_noise_scale]
    exact mul_pos hr.1 (Real.sqrt_pos.mpr (by linarith only [hg]))
  obtain ⟨K,hK,hM,hPoint⟩ := V0808GainBookPairedHilbertPoint.actual hBook hρ hW he.1 r₀ hR₀ D hD k hk hkP b
  have hER : ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm :=
    VisitTraceExtension.parallelChart_jets r₀.pack r₀.fill (pack_fill r₀ hR₀) e he.1 he.2
  let J := fun x : X=>-Real.log (heat μ 1 x)
  obtain ⟨hJ,hEq⟩ := V0808GainBookLocalEnergy.thermal_log (d:=d) μ k b
  let F := VisitStackAuxiliaryBPNativeRawCovector.rel J k b
  have hMarked (z : State d (M C.p h)) :=
    (show ColdStartV13.VisitStackBookLagAssembly.Marked μ R' P' e j'
        (r₀.pack (E z)) ((fderiv ℝ F z).comp r₀.fill) (K (E z)) from by
      have hh := hM (E z)
      rw [E.symm_apply_apply z,hEq] at hh
      exact hh)
  let K₀ := fun y a=>K y (Sum.inl a)
  have hK₀ : Continuous K₀ := continuous_pi (fun a=>(continuous_apply (Sum.inl a)).comp hK)
  have hLeft z := V0808GainBookRestrict.left C i hi v l hl μ R P c j
    hr.1 (r*g₁) (r*g₂) θ (fun z=>θ z.1 z.2)
    (fun z=>pairDefect μ r g₁ g₂ (θ (center P z.1)) (center P z.1) z.2)
    z (fderiv ℝ F z) (K (E z)) (hMarked z)
  have hRows := V0808GainBookTrueWordPay.sum C H hh i hi cl Λ ζ hs hp J hJ k hk hkP hLaw
    E hER.1.continuous hER.2.continuous W hl.le (fun _ _=>rfl) K₀ hK₀ hLeft
  have hRight := V0808GainBookSignedRightSlot.actual C H i v hi l hl node u Λ ζ
    hs hp J (hJ.of_le (by norm_num)) k hk hkP hLaw R P c j hParent θ hθ hER.1.continuous.measurable
    K hK hMarked
  have hMeas (j : ReadIdx (l.length+1)) : Measurable (fun y=>ENNReal.ofReal (‖K y j‖^2)) :=
    (((continuous_apply j).comp hK).norm.pow 2).measurable.ennreal_ofReal
  have hScale := V0808GainBookTariffScale.actual C (l.length+1) ((Nat.succ_le_of_lt hl).trans hh)
  refine (lintegral_mono (fun y=>(hPoint y).trans (mul_le_mul_of_nonneg_right hScale zero_le))).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum _ (fun j _=>hMeas j)]
  change ENNReal.ofReal (C.q⁻¹^11) *
    (∑ a : ReadIdx l.length ⊕ Option Bool,∫⁻ y,ENNReal.ofReal (‖K y a‖^2) ∂Γ) ≤ _
  rw [Fintype.sum_sum_type]
  change ENNReal.ofReal (C.q⁻¹^11)*((∑ a,∫⁻ y,ENNReal.ofReal (‖K₀ y a‖^2)∂Γ)+
     (∑ a : Option Bool,∫⁻ y,ENNReal.ofReal (‖K y (Sum.inr a)‖^2)∂Γ))≤_
  change (∑ a : Option Bool,∫⁻ y,ENNReal.ofReal (‖K y (Sum.inr a)‖^2) ∂Γ) =
    (∫⁻ x,energy C (root C w) (branch C H w) Λ ζ (some node) (zeroTime u) θ 1 s x p∂Λ.fst) at hRight
  rw [hRows,hRight]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  refine add_le_add ?_ le_rfl
  unfold S
  rw [Fintype.sum_option]
  exact add_le_add le_rfl (V0808GainBookAncestors.bank i hi l hl.le
    (V0808GainBookTrueWordPay.localCost C H cl Λ ζ s p))

#assert_standard_axioms ColdStartV13.V0808GainBookPairedFixedSigned.actual
end
end ColdStartV13.V0808GainBookPairedFixedSigned
