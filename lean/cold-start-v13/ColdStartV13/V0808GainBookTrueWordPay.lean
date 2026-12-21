import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainBookTrueWord
import ColdStartV13.V0808GainBookTrueBank
import ColdStartV13.V0808GainBookAncestors
import ColdStartV13.V0808GainBookRestrict
import ColdStartV13.V0808GainBookRootSlot
import ColdStartV13.V0808GainBookTrueSlot
import ColdStartV13.V0808GainBookLocalEnergy
import ColdStartV13.VisitStackAuxiliaryFixedLengthViewEnergy

/-! Exact finite-length, finite-precision payment of an entire original
chronological predecessor Book, on the already selected *full* chart
law. Each successive restriction keeps the one raw observation and its
one ambient relative log derivative. The word can be shorter than the
full active chronology (for a signed final ray) without changing Γ. -/
namespace ColdStartV13.V0808GainBookTrueWordPay
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitTriangularTrace (Tape extend)
open ColdStartV13.VisitStackScaledPath (Program center)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledReadRows (ReadIdx)
open ColdStartV13.VisitStackBookLagAssembly (Marked)
open ColdStartV13.VisitStackLocalReferenceFactor (pairDefect)
open ColdStartV13.VisitStackAuxiliaryFullLabels (N M)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitCoefficientLocalPiolaChart (times)
open ColdStartV13.VisitGrid (Clock outIndex)
open ColdStartV13.VisitController (rootIndices)
open ColdStartV13.VisitLocalActualRayEnvelope (boxNode rayPath)
open ColdStartV13.VisitAncestralStack (rayPath_rayAt)
open ColdStartV13.ComparisonTableTree (radius_bounds radius)
open ColdStartV13.VisitShift (endpoint)
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.Quadrature (node)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy)
open ColdStartV13.VisitCoefficientLocalEndpoint (energy)
open ColdStartV13.VisitCoefficientLocalBarePoint (Field)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential)
open ColdStartV13.V0808GainPhysicalSlots (fullSlots rows_nodup atNode)
open ColdStartV13.V0808GainBookAncestors (nodes)
open ColdStartV13.V0808GainBookAncestorClock (choice)
open ColdStartV13.V0808GainBookTrueWord (Word)
open scoped ENNReal BigOperators ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "T" => Tape X
private def prior (C : Data d) : Measure X := gibbs (scaledPotential C.U C.a)
local notation "gain" => ColdStartV13.VisitLocalLagTableEnergy.gain

def τ (C : Data d) (i : Clock C.p) := node ((2^C.p)^2) i/2

def localCost (C : Data d) (H : C.H=h+1) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (s p : ℝ)
    (w : N C.p h) : ℝ≥0∞ :=
  ∫⁻ x,energy C u (root C w) (branch C H w) true .lag Λ ζ 1 s x p ∂Λ.fst

def agrees (C : Data d) (H : C.H=h+1) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length≤h) (u : C.ClockChoice) : Prop :=
  ∀ w∈nodes i hi l hl,u (root C w) (branch C H w)=choice C l (root C w) (branch C H w)

/-- Same-law sum of all original chronological marks, with the
root at its own actual node and each predecessor at its own original
true output clock. The ambient array space and Γ are fixed in this
statement and remain unchanged in the induction. -/
theorem sum (C : Data d) (H : C.H=h+1) (hh : h≤C.k)
    (i : Clock C.p) (hi : i∈rootIndices C.p) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (J : X→ℝ) (hJ : ContDiff ℝ 2 J) (k : Joint X→ℝ)
    (hk : ContDiff ℝ 2 k) (hkP : ∀ v,0<k v)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k)
    (E : State d (M C.p h)≃State d (M C.p h)) (he : Continuous E) (heI : Continuous E.symm)
    {l : List (Clock C.p)} {R : Radii l.length} {P : Program X l.length}
    {c : T l.length≃T l.length} {j : Fin (l.length+1)→T l.length→ℝ}
    (W : Word C i (prior C) h l R P c j) :
    ∀ (hl : l.length≤h) (_ : agrees C H i hi l hl u),
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    let F := rel J k b
    let Γ := observed Λ ζ s p H E
    let S₀ := fullSlots i hi l hl
    let E₀ := chart S₀ (rows_nodup i hi l hl) c
    ∀ K : State d (M C.p h)→ReadIdx l.length→X, Continuous K →
    (∀ z,Marked (prior C) R P c j (S₀.pack (E₀ z)) ((fderiv ℝ F z).comp S₀.fill) (K (E z))) →
    (∑ a,∫⁻ y,ENNReal.ofReal (‖K y a‖^2) ∂Γ)=
      (∫⁻ x,scoreEnergy C (τ C i) Λ ζ s x p∂Λ.fst)+
        (((nodes i hi l hl).map (localCost C H u Λ ζ s p)).sum) := by
  induction W with
  | nil f θ ht hθ hM hF hI =>
    intro hl hu b F Γ S₀ E₀ K hK hMarked
    have hMeas (a : Bool) : Measurable (fun y=>ENNReal.ofReal (‖K y a‖^2)) :=
      (((continuous_apply a).comp hK).norm.pow 2).measurable.ennreal_ofReal
    simp only [nodes,List.map_nil,List.sum_nil,add_zero]
    change (∑ a : Bool,∫⁻ y,ENNReal.ofReal (‖K y a‖^2) ∂Γ)=_
    rw [←lintegral_finsetSum (μ:=Γ) (Finset.univ : Finset Bool) (fun a _=>hMeas a)]
    calc
      _=(∫⁻ y,ENNReal.ofReal (‖VisitStackAuxiliaryBPActualRootView.rootView C (τ C i) E θ F
              (ColdStartV13.VisitTerminalActualUpperLaw.pack y)‖^2) ∂Γ) := by
        apply lintegral_congr
        intro y
        let z := E.symm y
        have h := V0808GainBookRootSlot.actual C (τ C i) f θ _ F z E _ (hMarked z)
        rw [show E z=y from E.apply_symm_apply y] at h
        exact (ENNReal.ofReal_sum_of_nonneg (s:=Finset.univ)
          (f:=fun j : Bool=>‖K y j‖^2) (fun j _=>sq_nonneg _)).symm.trans (congrArg ENNReal.ofReal h)
      _=_ := VisitStackAuxiliaryFixedLengthViewEnergy.root_energy C H Λ ζ hs hp ht θ hM E he heI
        J hJ k hk hkP hLaw
  | @append l R P c j W v f θ hθ hM hF hI hParent ih =>
    intro hl hu b F Γ S₀ E₀ K hK hMarked
    let hpL : l.length<h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let w := atNode i hi l hpL
    let K₀ := fun y a=>K y (Sum.inl a)
    let K₁ := fun y a=>K y (Sum.inr a)
    let r := radius C.q i l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i l
    have hU₀ : agrees C H i hi l hpL.le u := by
      intro a ha
      exact (hu a (List.mem_cons_of_mem _ ha)).trans
        (V0808GainBookAncestors.old_clock C H i hi l v hpL.le a ha)
    have hK₀ : Continuous K₀ := continuous_pi (fun a=>(continuous_apply (Sum.inl a)).comp hK)
    have hFθ : f=fun y=>θ y.1 y.2 := funext (fun y=>(hθ y).symm)
    subst f
    have hIntro z := V0808GainBookRestrict.left C i hi v l hpL (prior C) R P c j hr.1
      (r*endpoint (C.q^2)) (r*0) θ (fun y=>θ y.1 y.2)
      (fun y=>pairDefect (prior C) r (endpoint (C.q^2)) 0 (θ (center P y.1)) (center P y.1) y.2)
      z (fderiv ℝ F z) (K (E z)) (hMarked z)
    have hL := ih hpL.le hU₀ K₀ hK₀ hIntro
    have hD (a : Option Bool) : Measurable (fun y=>ENNReal.ofReal (‖K₁ y a‖^2)) :=
      (((continuous_apply (Sum.inr a)).comp hK).norm.pow 2).measurable.ennreal_ofReal
    have hΩ : (∑ a : Option Bool,∫⁻ y,ENNReal.ofReal (‖K₁ y a‖^2) ∂Γ)=localCost C H u Λ ζ s p w := by
      have hClock : times true (u (root C w) (branch C H w))=boxNode (outIndex v) := by
        rw [hu w (show w∈nodes i hi (v::l) hl from List.mem_cons_self)]
        exact V0808GainBookAncestors.last_clock C H i hi l v hpL
      have hMatch : VisitCoefficientLocalNativeLag.Matches C
          (radius_bounds C.frame.q_pos C.frame.q_ceil (root C w).val (List.ofFn (branch C H w).2)).1
          (radius_bounds C.frame.q_pos C.frame.q_ceil (root C w).val (List.ofFn (branch C H w).2)).2
          true (u (root C w) (branch C H w)) θ := by
        intro x z
        rw [hClock]
        change θ x z=z+correction C.frame
          (radius_bounds C.frame.q_pos C.frame.q_ceil i (rayPath w.val)).1
          (radius_bounds C.frame.q_pos C.frame.q_ceil i (rayPath w.val)).2 (boxNode (outIndex v)) x z
        rw [show rayPath w.val=l from rayPath_rayAt (depth:=h) i l hpL.le]
        exact hM x z
      have hg : (gain true C.q)^2+(0:ℝ)^2<1 := by
        have h := C.frame.q_ceil
        have hs : 0≤1-(C.q^2)^2 :=
          sub_nonneg.mpr (pow_le_one₀ (sq_nonneg C.q) (h.trans (by norm_num)))
        simp only [ColdStartV13.VisitLocalLagTableEnergy.gain,ite_true,endpoint,Real.sq_sqrt hs,zero_pow (by decide : (2:ℕ)≠0),add_zero]
        linarith [sq_pos_of_pos (sq_pos_of_pos C.frame.q_pos)]
      rw [←lintegral_finsetSum _ (fun a _=>hD a)]
      calc
        _=(∫⁻ y,ENNReal.ofReal (‖VisitStackAuxiliaryBPActualRowView.localView C w 0 0 E θ true F
                (ColdStartV13.VisitTerminalActualUpperLaw.pack y)‖^2) ∂Γ) := by
          apply lintegral_congr
          intro y
          let z := E.symm y
          have hm := V0808GainGridBookAnyRight.actual C i hi v l hpL R P c j
            0 0 (endpoint (C.q^2)) 0 θ F (hParent 0 0) z (K (E z)) (hMarked z)
          have hmarks := V0808GainBookTrueSlot.observed_true C w 0 0 θ E F z
          rw [show E z=y from E.apply_symm_apply y] at hm hmarks
          exact (ENNReal.ofReal_sum_of_nonneg (s:=Finset.univ)
            (f:=fun j : Option Bool=>‖K₁ y j‖^2) (fun j _=>sq_nonneg _)).symm.trans
            (hm.trans (congrArg ENNReal.ofReal hmarks))
        _=_ := V0808GainBookLocalEnergy.local_energy C H hh w u true Λ ζ hs hp 0 0 θ hF hI hg E he heI
          J hJ k hk hkP hLaw hMatch
    change (∑ a : ReadIdx l.length ⊕ Option Bool,∫⁻ y,ENNReal.ofReal (‖K y a‖^2) ∂Γ)=_
    rw [Fintype.sum_sum_type]
    change (∑ a,∫⁻ y,ENNReal.ofReal (‖K₀ y a‖^2) ∂Γ)+
        (∑ a,∫⁻ y,ENNReal.ofReal (‖K₁ y a‖^2) ∂Γ)=_
    rw [hL,hΩ]
    simp only [nodes,List.map_cons,List.sum_cons]
    ac_rfl

#assert_standard_axioms ColdStartV13.V0808GainBookTrueWordPay.sum
end
end ColdStartV13.V0808GainBookTrueWordPay
