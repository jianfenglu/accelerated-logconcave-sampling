import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainGridBookAnyRight
import ColdStartV13.V0808GainGridRefreshAnchor

/-! The genuine last signed row of the selected Book, in the same
law Γ as the root and predecessors. The left word never changes,
and all three right marks are the ones from the same original Book. -/
namespace ColdStartV13.V0808GainBookSignedRightSlot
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
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.VisitGrid (Clock Cube)
open ColdStartV13.VisitController (rootIndices)
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.VisitAncestralStack (rawTrace rawCenter rayPath_rayAt)
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath)
open ColdStartV13.ComparisonPhysicalDraws (Input)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential)
open ColdStartV13.V0808GainPhysicalSlots (fullSlots rows_nodup atNode)
open ColdStartV13.V0808GainGridWideMark (energy pairTimes pairG₁ pairG₂)
open ColdStartV13.V0808GainGridRefreshAnchor (zeroTime)
open scoped ENNReal BigOperators ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "T" => Tape X

theorem actual (C : Data d) (H : C.H=h+1)
    (i v : Clock C.p) (hi : i∈rootIndices C.p) (l : List (Clock C.p)) (hl : l.length<h)
    (node : Cube C.p) (u : Icc (0:ℝ) 1)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (J : X→ℝ) (hJ : ContDiff ℝ 1 J) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k)
    (hkP : ∀ y,0<k y)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k)
    (R : Radii l.length) (P : Program X l.length)
    (c : T l.length≃T l.length) (j : Fin (l.length+1)→T l.length→ℝ)
    (hParent : ∀ z : Input C.p (h+1) d,
      center P (c (rawTrace 0 0 i z l))=rawCenter C.frame 0 0 i l z)
    (θ : X→B≃ᵐB) :
    let w := atNode i hi l hl
    let r := radius C.q i l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i l
    (∀ x z,θ x z=z+correction C.frame hr.1 hr.2 (pairTimes (zeroTime u) (some node)) x z) →
    let s₀ := fullSlots i hi (v::l) (Nat.succ_le_of_lt hl)
    let e := extend c (center P) (fun x=>(θ x).toEquiv)
    let E := chart s₀ (rows_nodup i hi (v::l) (Nat.succ_le_of_lt hl)) e
    Measurable E →
    let g₁ := pairG₁ C.q (some node)
    let g₂ := pairG₂ C.q C.L (some node)
    let μ := gibbs (scaledPotential C.U C.a)
    let j' := Fin.snoc (fun a (w : T (l.length+1))=>j a w.1)
      (fun w=>pairDefect μ r g₁ g₂ (θ (center P w.1)) (center P w.1) w.2)
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    let F := rel J k b
    let Γ := observed Λ ζ s p H E
    ∀ K : State d (M C.p h)→ReadIdx (l.length+1)→X,Continuous K →
      (∀ z,Marked μ (R.append r hr.1) (.block P (r*g₁) (r*g₂) (fun y=>θ y.1 y.2))
        e j' (s₀.pack (E z)) ((fderiv ℝ F z).comp s₀.fill) (K (E z))) →
      (∑ a : Option Bool,∫⁻ y,ENNReal.ofReal (‖K y (Sum.inr a)‖^2)∂Γ)=
      ∫⁻ x,energy C (root C w) (branch C H w) Λ ζ (some node) (zeroTime u) θ 1 s x p∂Λ.fst := by
  intro w r hr hθ s₀ e E hE g₁ g₂ μ j' b F Γ K hK hMarked
  let G := fun y=>ENNReal.ofReal (∑ a : Option Bool,‖K y (Sum.inr a)‖^2)
  have hG (a : Option Bool) : Measurable (fun y=>ENNReal.ofReal (‖K y (Sum.inr a)‖^2)) :=
    (((continuous_apply (Sum.inr a)).comp hK).norm.pow 2).measurable.ennreal_ofReal
  have hGm : Measurable G := by
    unfold G
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun a _=>sq_nonneg _)]
    exact Finset.measurable_sum _ (fun a _=>hG a)
  have hL : List.ofFn (branch C H w).2=l := rayPath_rayAt (depth:=h) i l hl.le
  have hθ' (x : X) (z : B) : θ x z=z+correction C.frame
      (radius_bounds C.frame.q_pos C.frame.q_ceil (root C w).val (List.ofFn (branch C H w).2)).1
      (radius_bounds C.frame.q_pos C.frame.q_ceil (root C w).val (List.ofFn (branch C H w).2)).2
      (pairTimes (zeroTime u) (some node)) x z := by
    rw [show (root C w).val=i from rfl,hL]
    exact hθ x z
  rw [←lintegral_finsetSum _ (fun a _=>hG a)]
  have hEq : (fun y=>∑ a : Option Bool,ENNReal.ofReal (‖K y (Sum.inr a)‖^2))=G := by
    funext y
    exact (ENNReal.ofReal_sum_of_nonneg (fun a _=>sq_nonneg (‖K y (Sum.inr a)‖))).symm
  rw [hEq]
  exact V0808GainGridWideMark.at_length C H w Λ J hJ ζ hs hp 0 0 (some node) (zeroTime u)
    θ E hE k hk hkP hLaw G hGm hθ' (fun z=>
      V0808GainGridBookAnyRight.actual C i hi v l hl R P c j 0 0 g₁ g₂ θ F hParent z
        (K (E z)) (hMarked z))

#assert_standard_axioms ColdStartV13.V0808GainBookSignedRightSlot.actual
end
end ColdStartV13.V0808GainBookSignedRightSlot
