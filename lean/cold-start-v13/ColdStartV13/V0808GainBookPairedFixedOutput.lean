import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainBookPairedHilbertPoint
import ColdStartV13.V0808GainBookTrueWordPay
import ColdStartV13.VisitCoefficientLocalNativeLag
import ColdStartV13.VisitCoefficientLocalEndpoint
import ColdStartV13.VisitCoefficientLocalPiolaChart
import ColdStartV13.V0808GainBookTariffScale

/-! Exact original same-Book paired position-defect/array payment.
Change only the terminal readout to keep its nonnegative position
square. Selected rows, clocks, original measured law and tariffs are
identical to the scalar lag proof. -/
namespace ColdStartV13.V0808GainBookPairedFixedOutput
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
open ColdStartV13.VisitCoefficientLocalPiolaChart (times)
open ColdStartV13.VisitCoefficientLocalBarePoint (Field)
open ColdStartV13.VisitLocalLagTableEnergy (gain)
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath)
open ColdStartV13.VisitAncestralStack (rayPath_rayAt)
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

/-- Abstract finite readout: do the two sum/measure transfers without
reducing the physical Book, the column, or the underlying norm instance. -/
private theorem pay_measured_slots {Y I J : Type*} [MeasurableSpace Y]
    [Fintype I] [Fintype J] (ν : Measure Y) (f : Y→ℝ≥0∞)
    (slot : (I ⊕ J)→Y→ℝ≥0∞) (fee cap : ℝ≥0∞) (hfee : fee≠⊤)
    (hm : ∀ a,Measurable (slot a))
    (hp : ∀ y,f y≤fee*(∑ a : I ⊕ J,slot a y))
    (hb : (∑ a : I,∫⁻ y,slot (Sum.inl a) y ∂ν)+
      (∑ a : J,∫⁻ y,slot (Sum.inr a) y ∂ν)≤cap) :
    (∫⁻ y,f y ∂ν)≤fee*cap := by
  calc
    _≤∫⁻ y,fee*(∑ a : I ⊕ J,slot a y) ∂ν := lintegral_mono hp
    _=fee*(∑ a : I ⊕ J,∫⁻ y,slot a y ∂ν) := by
      rw [lintegral_const_mul' _ _ hfee,lintegral_finsetSum _ (fun a _=>hm a)]
    _=fee*((∑ a : I,∫⁻ y,slot (Sum.inl a) y ∂ν)+
      (∑ a : J,∫⁻ y,slot (Sum.inr a) y ∂ν)) :=
      congrArg (fun t : ℝ≥0∞=>fee*t) (Fintype.sum_sum_type (fun a=>∫⁻ y,slot a y ∂ν))
    _≤_ := mul_le_mul_of_nonneg_left hb zero_le

/-- The native stock ledger pays the exact preceding path and its newest
clock. Keep the checked no-duplicate bank comparison opaque to the
large Hilbert proof. -/
private theorem paid_path_extension (C : Data d) (H : C.H=h+1)
    (i v : Clock C.p) (hi : i∈rootIndices C.p) (l : List (Clock C.p))
    (hl : l.length<h) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (s p : ℝ) :
    let toll := V0808GainBookTrueWordPay.localCost C H u Λ ζ s p
    let init := ∫⁻ x,VisitCoefficientInitialOmega.scoreEnergy C (τ C i) Λ ζ s x p ∂Λ.fst
    (init+((V0808GainBookAncestors.nodes i hi l hl.le).map toll).sum)+
      toll (atNode i hi l hl)≤S C H u (τ C i) Λ ζ s p := by
  intro toll init
  let L := ((V0808GainBookAncestors.nodes i hi l hl.le).map toll).sum
  let a := toll (atNode i hi l hl)
  have hBank : a+L≤∑ w,toll w := by
    have hBook := V0808GainBookAncestors.bank i hi (v::l) (Nat.succ_le_of_lt hl) toll
    change a+L≤∑ w,toll w at hBook
    exact hBook
  have hBill : S C H u (τ C i) Λ ζ s p=init+∑ w,toll w := by
    unfold S
    exact Fintype.sum_option _
  change (init+L)+a≤_
  rw [hBill,add_assoc,add_comm L a]
  exact add_le_add (le_refl init) hBank

theorem actual (C : Data d) (H : C.H=h+1) (hh : h≤C.k)
    (i v : Clock C.p) (hi : i∈rootIndices C.p) (l : List (Clock C.p)) (hl : l.length<h)
    (u : Icc (0:ℝ) 1)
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
    (∀ x z,θ x z=z+correction C.frame hr.1 hr.2 (times true u) x z) →
    let g₁ := gain true C.q
    let g₂ : ℝ := 0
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
    let cl := V0808GainBookAncestorClock.withCurrent C l (fun _ _=>u)
    (∫⁻ y,ENNReal.ofReal (‖dx (fderiv ℝ L y-fderiv ℝ (rawLog (paidPrior C) (raw k b)) (E.symm y))‖^2+
        ‖Δ.symm (G L y-lift b (Z k b E y))‖^2) ∂Γ)≤
      ENNReal.ofReal (C.q⁻¹^11)*S C H cl (τ C i) Λ ζ s p := by
  intro r hr hθ g₁ g₂ R' P' hW e r₀ hR₀ D hD E b ρ L Δ Γ cl
  let w := atNode i hi l hl
  let μ := paidPrior C
  let : IsProbabilityMeasure μ :=
    gibbs_probability (scaled_integrable C.pars.1
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
        C.hsc C.hU.continuous C.x₀ C.hmode))
  let j' : Fin (l.length+1+1)→T (l.length+1)→ℝ :=
    Fin.snoc (α:=fun _=>T (l.length+1)→ℝ)
      (fun a (z : T (l.length+1))=>j a z.1)
      (fun z : T (l.length+1)=>pairDefect μ r g₁ g₂ (θ (center P z.1)) (center P z.1) z.2)
  have hg : g₁^2+g₂^2<1 := by
    have hs : 0≤1-(C.q^2)^2 :=
      sub_nonneg.mpr (pow_le_one₀ (sq_nonneg C.q) (C.frame.q_ceil.trans (by norm_num)))
    simp only [g₁,g₂,gain,ite_true,VisitShift.endpoint,Real.sq_sqrt hs,zero_pow (by decide : (2:ℕ)≠0),add_zero]
    linarith [sq_pos_of_pos (sq_pos_of_pos C.frame.q_pos)]
  let hBook : Book μ R' P' ρ e j' :=
    .append (V0808GainBookTrueWord.as_book C i μ W) hCi hr.1 g₁ g₂ hg
      (fun z=>θ z.1 z.2) θ (fun _=>rfl) hF hI
  have he := tape_extend_jets c (center P) (fun x=>(θ x).toEquiv) hC hCi (center_smooth P) hF hI
  have hρ : 0<ρ := by
    change 0<r*noiseScale g₁ g₂
    rw [local_noise_scale]
    change 0 < r * Real.sqrt (1 - g₁^2 - g₂^2)
    have hRad : 0 < 1-g₁^2-g₂^2 := by linarith only [hg]
    exact mul_pos hr.1 (Real.sqrt_pos.mpr hRad)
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
  have hAg : V0808GainBookTrueWordPay.agrees C H i hi l hl.le cl := by
    intro z hz
    exact V0808GainBookAncestorClock.withCurrent_before C l _ _ _
      (V0808GainBookAncestors.depth_lt i hi l hl.le z hz)
  have hRows := V0808GainBookTrueWordPay.sum C H hh i hi cl Λ ζ hs hp J hJ k hk hkP hLaw
    E hER.1.continuous hER.2.continuous W hl.le hAg K₀ hK₀ hLeft
  have hMatch : VisitCoefficientLocalNativeLag.Matches C
      (radius_bounds C.frame.q_pos C.frame.q_ceil (root C w).val (List.ofFn (branch C H w).2)).1
      (radius_bounds C.frame.q_pos C.frame.q_ceil (root C w).val (List.ofFn (branch C H w).2)).2
      true (cl (root C w) (branch C H w)) θ := by
    have hu : cl (root C w) (branch C H w)=u :=
      V0808GainBookAncestorClock.withCurrent_current C l _ _ _ rfl
    have hPath : List.ofFn (branch C H w).2=l := rayPath_rayAt (depth:=h) i l hl.le
    intro x z
    rw [hu,show (root C w).val=i from rfl,hPath]
    exact hθ x z
  have hRight : (∑ a : Option Bool,∫⁻ y,ENNReal.ofReal (‖K y (Sum.inr a)‖^2)∂Γ)=
      V0808GainBookTrueWordPay.localCost C H cl Λ ζ s p w := by
    have hMeas (a : Option Bool) : Measurable (fun y=>ENNReal.ofReal (‖K y (Sum.inr a)‖^2)) :=
      (((continuous_apply (Sum.inr a)).comp hK).norm.pow 2).measurable.ennreal_ofReal
    rw [←lintegral_finsetSum _ (fun a _=>hMeas a)]
    calc
      _=(∫⁻y,ENNReal.ofReal (‖VisitStackAuxiliaryBPActualRowView.localView C w 0 0 E θ true F
          (ColdStartV13.VisitTerminalActualUpperLaw.pack y)‖^2)∂Γ) := by
        apply lintegral_congr
        intro y
        let z := E.symm y
        have hm := V0808GainGridBookAnyRight.actual C i hi v l hl R P c j 0 0 g₁ g₂ θ F hParent z
          (K (E z)) (hMarked z)
        have hRead := V0808GainBookTrueSlot.observed_true C w 0 0 θ E F z
        rw [show E z=y from E.apply_symm_apply y] at hm hRead
        rw [←ENNReal.ofReal_sum_of_nonneg (fun a _=>sq_nonneg (‖K y (Sum.inr a)‖))]
        exact hm.trans (congrArg ENNReal.ofReal hRead)
      _=_ := V0808GainBookLocalEnergy.local_energy C H hh w cl true Λ ζ hs hp 0 0 θ hF hI hg E
        hER.1.continuous hER.2.continuous J hJ k hk hkP hLaw hMatch
  let pay (a : ReadIdx l.length ⊕ Option Bool) (y : State d (M C.p h)) :=
    ENNReal.ofReal (‖K y a‖^2)
  have hScale := V0808GainBookTariffScale.actual C (l.length+1) ((Nat.succ_le_of_lt hl).trans hh)
  refine pay_measured_slots Γ _ pay (ENNReal.ofReal (C.q⁻¹^11))
    (S C H cl (τ C i) Λ ζ s p) ENNReal.ofReal_ne_top ?_ ?_ ?_
  · intro a
    exact (((continuous_apply a).comp hK).norm.pow 2).measurable.ennreal_ofReal
  · intro y
    exact (hPoint y).trans (mul_le_mul_of_nonneg_right hScale zero_le)
  · exact (congrArg₂ (· + ·) hRows hRight).le.trans
      (paid_path_extension C H i v hi l hl cl Λ ζ s p)

#assert_standard_axioms ColdStartV13.V0808GainBookPairedFixedOutput.actual
end
end ColdStartV13.V0808GainBookPairedFixedOutput
