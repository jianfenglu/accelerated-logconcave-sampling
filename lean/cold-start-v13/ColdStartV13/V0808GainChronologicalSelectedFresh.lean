import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalAnchorRead
import ColdStartV13.V0808GainChronologicalFreshFee
import ColdStartV13.V0808GainGridBookMarkedProjection
import ColdStartV13.V0808GainPhysicalSlots
import ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress

/-! Exact fresh price for the actual last summand of a selected Book.
The shortened prefix chart is used only for a deterministic centre
read; all costs are under the original full ambient E observation. -/
namespace ColdStartV13.V0808GainChronologicalSelectedFresh
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace (Tape extend)
open ColdStartV13.VisitNativeTraceRead (Slots pack_fill)
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitTraceExtension (read_replace)
open ColdStartV13.VisitStackScaledPath (Program center)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledReadRows (ReadIdx)
open ColdStartV13.VisitStackBookLagAssembly (Marked)
open ColdStartV13.VisitStackBookLagStep (rawTail)
open ColdStartV13.VisitStackPaidRiesz (pairPaid)
open ColdStartV13.VisitStackAuxiliaryFreshConsumer (sourceScore)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.VisitGrid (Clock time tilt)
open ColdStartV13.VisitController (rootIndices)
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath)
open ColdStartV13.VisitAncestralStack (rayPath_rayAt)
open ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.V0808GainPhysicalSlots (fullSlots rows_nodup atNode)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitStackFullSourceLaw (rawLog)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.GibbsCurvature
open ColdStartV13.V0808GainChronologicalAnchorRead (tail_zero pair_mark_zero)
open scoped BigOperators ENNReal ContDiff
noncomputable section
variable {d h : ℕ}

/-- Isolate the zero-covector projection at its native tape type.  In
particular the dependent Marked certificate is never rewritten through
the full physical chart when reading the inverse tail. -/
private theorem marked_fresh_at {n : ℕ} (μ : Measure (Space d))
    (R : Radii n) (P : Program (Space d) n) (r : ℝ) (hr : 0<r) (g₁ g₂ : ℝ)
    (c : Tape (Space d) n≃Tape (Space d) n)
    (θ : Space d→(Space d×Space d)≃ᵐ(Space d×Space d))
    (j : Fin (n+2)→Tape (Space d) (n+1)→ℝ)
    (pre : Tape (Space d) (n+1)) (q : Tape (Space d) (n+1)→L[ℝ]ℝ)
    (K : ReadIdx (n+1)→Space d) :
    let e := extend c (center P) (fun x=>(θ x).toEquiv)
    Marked μ (R.append r hr) (.block P (r*g₁) (r*g₂) (fun y=>θ y.1 y.2)) e j
      (e pre) q K →
    rawTail q=0 →
    ∀ a : Option Bool, K (.inr a)=
      pairPaid r (sourceScore μ r g₁ g₂ θ (center P (c pre.1),pre.2)) a := by
  intro e hMarked hZero a
  have hk := V0808GainGridBookMarkedProjection.marked_right μ hMarked
    R P r hr g₁ g₂ c θ (fun y=>θ y.1 y.2) rfl rfl rfl a
  rw [hZero,pair_mark_zero] at hk
  have hTail : (e.symm (e pre)).2=pre.2 :=
    congrArg (fun a : Tape (Space d) n×(Space d×Space d)=>a.2) (e.symm_apply_apply pre)
  have hSource : (center P (e pre).1,(e.symm (e pre)).2)=(center P (c pre.1),pre.2) :=
    Prod.ext rfl hTail
  exact hk.trans (congrArg
    (fun read : Space d×(Space d×Space d)=>pairPaid r (sourceScore μ r g₁ g₂ θ read) a)
    hSource)

/-- Reuse the exact finite-sum and measure identities, without running
a reverse simplifier through the nested observed-law integral. -/
private theorem sum_read_from_integral {S : Type*} [MeasurableSpace S]
    (ν : Measure S) (row : Option Bool→S→ℝ≥0∞) (F : S→ℝ≥0∞) (cap : ℝ≥0∞)
    (hm : ∀ a,Measurable (row a))
    (hF : ∀ y,F y=∑ a : Option Bool,row a y)
    (hCap : (∫⁻ y,F y ∂ν)≤cap) :
    (∑ a : Option Bool,∫⁻ y,row a y ∂ν)≤cap := by
  calc
    (∑ a : Option Bool,∫⁻ y,row a y ∂ν)=∫⁻ y,∑ a : Option Bool,row a y ∂ν :=
      (lintegral_finsetSum _ (fun a _=>hm a)).symm
    _=∫⁻ y,F y ∂ν := lintegral_congr (fun y=>(hF y).symm)
    _≤cap := hCap

/-- Keep the norm instance abstract while transferring the already proved
pointwise equality into the measurable finite-sum bill. -/
private theorem finish_measured_square {S I X : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [NormedAddCommGroup X]
    (ν : Measure S) (K : S→I→X) (hK : Continuous K) (sel : Option Bool→I)
    (score : S→Option Bool→X) (cap : ℝ≥0∞)
    (hPoint : ∀ y a,K y (sel a)=score y a)
    (hFee : let F := fun y=>ENNReal.ofReal (∑ a : Option Bool,‖score y a‖^2)
      Measurable F → (∫⁻ y,F y ∂ν)≤cap) :
    (∑ a : Option Bool,∫⁻ y,ENNReal.ofReal (‖K y (sel a)‖^2) ∂ν)≤cap := by
  let F := fun y=>ENNReal.ofReal (∑ a : Option Bool,‖score y a‖^2)
  let row := fun a y=>ENNReal.ofReal (‖K y (sel a)‖^2)
  have hm (a : Option Bool) : Measurable (row a) :=
    (((continuous_apply (sel a)).comp hK).norm.pow 2).measurable.ennreal_ofReal
  have hF (y : S) : F y=∑ a : Option Bool,row a y := by
    calc
      F y=ENNReal.ofReal (∑ a : Option Bool,‖K y (sel a)‖^2) :=
        congrArg ENNReal.ofReal (Finset.sum_congr rfl
          (fun a _=>congrArg (fun x : X=>‖x‖^2) (hPoint y a).symm))
      _=_ := ENNReal.ofReal_sum_of_nonneg (fun a _=>sq_nonneg (‖K y (sel a)‖))
  have hFm : Measurable F := by
    have e : F=(fun y=>∑ a : Option Bool,row a y) := funext hF
    rw [e]
    exact Finset.measurable_sum _ (fun a _=>hm a)
  exact sum_read_from_integral ν row F cap hm hF (hFee hFm)

private theorem fitted_radius_transport {p : ℕ} {q L r ρ : ℝ}
    (F : ComparisonTableTree.Frame p q L (Space d))
    (hr : 0<r ∧ r≤1) (hρ : 0<ρ ∧ ρ≤1) (u : Times)
    (θ : Space d→(Space d×Space d)≃ᵐ(Space d×Space d))
    (hRadius : ρ=r)
    (fit : ∀ x z,θ x z=z+correction F hr.1 hr.2 u x z) :
    ∀ x z,θ x z=z+correction F hρ.1 hρ.2 u x z := by
  subst ρ
  exact fit

-- These named nested binders are used after unpacking the uniform witness.
-- Keep the caller's argument names and scope that linter exception here only.
set_option linter.unusedVariables false in
set_option maxHeartbeats 750000 in
/-- Read the recorded output-clock (or current cube) directly from its
true address. The fresh tariff is for this very fitted θ, not for a
root or fixed auxiliary zero-clock chosen to simplify the bound. -/
theorem actual_uniform (target : ℕ) :
    ∃ Amin : ℕ, ∀ {h d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (H : C.H=h+1) (i v : Clock C.p) (hi : i∈rootIndices C.p)
        (l : List (Clock C.p)) (hl : l.length<h)
        (u : Times) (θ : Space d→(Space d×Space d)≃ᵐ(Space d×Space d)),
      let r := radius C.q i l
      let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i l
      (∀ x z,θ x z=z+correction C.frame hr.1 hr.2 u x z) →
      ∀ (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ζ : Reduction C.p (h+1)) {s q : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q)
        (E : State d (M C.p h)≃State d (M C.p h)) (hE : Measurable E)
        (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
        (R : Radii l.length) (P : Program (Space d) l.length)
        (c : Tape (Space d) l.length≃Tape (Space d) l.length)
        (j : Fin (l.length+2)→Tape (Space d) (l.length+1)→ℝ)
        (K : State d (M C.p h)→ReadIdx (l.length+1)→Space d) (hK : Continuous K),
      let w := atNode i hi l hl
      let W := slot (p:=C.p) (h:=h) (some (.inl w))
      let G := slot (p:=C.p) (h:=h) (some (.inr w))
      let b := column ζ s q
      let g₁ := time C.p (C.q^2) u.2.1
      let g₂ := tilt (C.q^2) C.L u.2.2
      let e := extend c (center P) (fun x=>(θ x).toEquiv)
      let slots := fullSlots i hi (v::l) (Nat.succ_le_of_lt hl)
      let E₁ := chart slots (rows_nodup i hi (v::l) (Nat.succ_le_of_lt hl)) e
      b W=0 → b G=0 →
      (∀ z,Marked (gibbs (scaledPotential C.U C.a)) (R.append r hr.1) (.block P (r*g₁) (r*g₂) (fun y=>θ y.1 y.2)) e j
        (slots.pack (E₁ z)) ((fderiv ℝ (rawLog (gibbs (scaledPotential C.U C.a)) (raw k b)) z).comp slots.fill) (K (E z))) →
      (∑ a : Option Bool,∫⁻ y,ENNReal.ofReal (‖K y (.inr a)‖^2) ∂observed Λ ζ s q rfl E)≤
        ENNReal.ofReal ((base C)⁻¹^target) := by
  obtain ⟨A₀,hA₀⟩ := V0808GainChronologicalFreshFee.fixed_uniform target
  refine ⟨A₀,?_⟩
  intro h d C hA H i v hi l hl u θ r hr hθ Λ _ ζ s q hs hq E hE k hk hkP R P c j K hK
    w W G b g₁ g₂ e slots E₁ hW hG hMarked
  let μ := gibbs (scaledPotential C.U C.a)
  let R₀ := fullSlots i hi l hl.le
  let Γ := observed Λ ζ s q rfl E
  let mark (rad : ℝ) (y : State d (M C.p h)) : Option Bool→Space d :=
    let z := E.symm y
    pairPaid rad (sourceScore μ rad g₁ g₂ θ
      (center P (c (R₀.pack z)),readBlock W z.2,readBlock G z.2))
  let price (rad : ℝ) (y : State d (M C.p h)) : ℝ≥0∞ :=
    ENNReal.ofReal (∑ a : Option Bool,‖mark rad y a‖^2)
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
      C.hsc C.hU.continuous C.x₀ C.hmode))
  have hPoint (y : State d (M C.p h)) (a : Option Bool) :
      K y (.inr a)=mark r y a := by
    let z := E.symm y
    let pre := slots.pack z
    let Q := (fderiv ℝ (rawLog μ (raw k b)) z).comp slots.fill
    have hZ : rawTail Q=0 := tail_zero μ k hk hkP b z R₀ W G hW hG
    have hRead : slots.pack (E₁ z)=e pre :=
      read_replace slots.pack slots.fill (pack_fill slots (rows_nodup i hi (v::l)
        (Nat.succ_le_of_lt hl))) e z
    have hMk : Marked μ (R.append r hr.1) (.block P (r*g₁) (r*g₂) (fun y=>θ y.1 y.2))
        e j (e pre) Q (K (E z)) :=
      Eq.mp (congrArg
        (fun read : Tape (Space d) (l.length+1)=>
          Marked μ (R.append r hr.1) (.block P (r*g₁) (r*g₂) (fun y=>θ y.1 y.2))
            e j read Q (K (E z))) hRead) (hMarked z)
    have hAt := marked_fresh_at μ R P r hr.1 g₁ g₂ c θ j pre Q (K (E z)) hMk hZ a
    have hEY : E z=y := E.apply_symm_apply y
    rw [hEY] at hAt
    exact hAt
  have hSlots : (W::G::R₀.rows).Nodup := rows_nodup i hi (v::l) (Nat.succ_le_of_lt hl)
  have hW' : W∉R₀.rows := fun h=> (List.nodup_cons.mp hSlots).1 (List.mem_cons_of_mem _ h)
  have hG' : G∉R₀.rows := (List.nodup_cons.mp (List.nodup_cons.mp hSlots).2).1
  have hWG : W≠G := fun h=> (List.nodup_cons.mp hSlots).1 (List.mem_cons.mpr (Or.inl h))
  have hray : List.ofFn (branch C H w).2=l := rayPath_rayAt i l hl.le
  let ρ := radius C.q (root C w).val (List.ofFn (branch C H w).2)
  let hρ : 0<ρ ∧ ρ≤1 :=
    radius_bounds C.frame.q_pos C.frame.q_ceil (root C w).val (List.ofFn (branch C H w).2)
  have hRadius : ρ=r := congrArg (radius C.q (root C w).val) hray
  have hfit : ∀ x z,θ x z=z+correction C.frame hρ.1 hρ.2 u x z :=
    fitted_radius_transport C.frame hr hρ u θ hRadius hθ
  let cap := ENNReal.ofReal ((base C)⁻¹^target)
  have hFee : Measurable (price ρ) → (∫⁻ y,price ρ y ∂Γ)≤cap :=
    hA₀ (h:=h) (d:=d) (n:=l.length) C hA (root C w) (branch C H w) u θ
      hfit Λ ζ hs hq E hE P c R₀ W G hWG hW' hG' hW hG
  have hFeeAt : Measurable (price r) → (∫⁻ y,price r y ∂Γ)≤cap :=
    Eq.mp (congrArg
      (fun rad : ℝ=>Measurable (price rad) → (∫⁻ y,price rad y ∂Γ)≤cap)
      hRadius) hFee
  exact finish_measured_square Γ K hK (fun a=>(.inr a : ReadIdx (l.length+1)))
    (mark r) cap hPoint hFeeAt

-- The nested named arguments are forwarded by the uniform theorem below.
set_option linter.unusedVariables false in
theorem actual (target : ℕ) :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (H : C.H=h+1) (i v : Clock C.p) (hi : i∈rootIndices C.p)
        (l : List (Clock C.p)) (hl : l.length<h)
        (u : Times) (θ : Space d→(Space d×Space d)≃ᵐ(Space d×Space d)),
      let r := radius C.q i l
      let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i l
      (∀ x z,θ x z=z+correction C.frame hr.1 hr.2 u x z) →
      ∀ (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ζ : Reduction C.p (h+1)) {s q : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q)
        (E : State d (M C.p h)≃State d (M C.p h)) (hE : Measurable E)
        (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
        (R : Radii l.length) (P : Program (Space d) l.length)
        (c : Tape (Space d) l.length≃Tape (Space d) l.length)
        (j : Fin (l.length+2)→Tape (Space d) (l.length+1)→ℝ)
        (K : State d (M C.p h)→ReadIdx (l.length+1)→Space d) (hK : Continuous K),
      let w := atNode i hi l hl
      let W := slot (p:=C.p) (h:=h) (some (.inl w))
      let G := slot (p:=C.p) (h:=h) (some (.inr w))
      let b := column ζ s q
      let g₁ := time C.p (C.q^2) u.2.1
      let g₂ := tilt (C.q^2) C.L u.2.2
      let e := extend c (center P) (fun x=>(θ x).toEquiv)
      let slots := fullSlots i hi (v::l) (Nat.succ_le_of_lt hl)
      let E₁ := chart slots (rows_nodup i hi (v::l) (Nat.succ_le_of_lt hl)) e
      b W=0 → b G=0 →
      (∀ z,Marked (gibbs (scaledPotential C.U C.a)) (R.append r hr.1) (.block P (r*g₁) (r*g₂) (fun y=>θ y.1 y.2)) e j
        (slots.pack (E₁ z)) ((fderiv ℝ (rawLog (gibbs (scaledPotential C.U C.a)) (raw k b)) z).comp slots.fill) (K (E z))) →
      (∑ a : Option Bool,∫⁻ y,ENNReal.ofReal (‖K y (.inr a)‖^2) ∂observed Λ ζ s q rfl E)≤
        ENNReal.ofReal ((base C)⁻¹^target) := by
  obtain ⟨A,hA⟩ := actual_uniform target
  exact ⟨A,fun C hC=>hA (h:=h) C hC⟩

end
end ColdStartV13.V0808GainChronologicalSelectedFresh
#assert_standard_axioms ColdStartV13.V0808GainChronologicalSelectedFresh.actual
#print axioms ColdStartV13.V0808GainChronologicalSelectedFresh.actual

#assert_standard_axioms ColdStartV13.V0808GainChronologicalSelectedFresh.actual_uniform
