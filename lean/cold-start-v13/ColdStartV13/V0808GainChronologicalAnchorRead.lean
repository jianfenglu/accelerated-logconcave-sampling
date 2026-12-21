import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainBookHilbertPoint
import ColdStartV13.V0808GainNativeTangents
import ColdStartV13.VisitStackAuxiliaryFreshConsumer

/-! Exact s=0 / uniform ζ=0 readback for original chronological fits.
The common raw pairing is against the old OU-observed phase. The fresh
book summands retain the actual chart, actual physical radii and heat
references; none of this uses a terminal (star) chart or reference. -/
namespace ColdStartV13.V0808GainChronologicalAnchorRead
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitNativeTraceRead (Slots atom)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size slot)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitSparePhysical (precisionGain observedColumn scaledSpare)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.V0808UniformGainColumn (scaledReduction uniformRetained)
open ColdStartV13.V0808GainNativeTangents (compactPath)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (body select select_cast select_root)
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction)
open ColdStartV13.VisitStackScaledPath (Program center)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackTapeLagRouting (read)
open ColdStartV13.VisitStackScaledReadRows (ReadIdx takeRead)
open ColdStartV13.VisitStackScaledReadIdentity (scaleReads)
open ColdStartV13.VisitStackBookLagStep (rawTail)
open ColdStartV13.VisitStackPaidLagPacking (appendMarks append_test)
open ColdStartV13.VisitStackPaidRiesz (pairPaid rootPaid)
open ColdStartV13.VisitStackActualGainLag (pairMark pairLog)
open ColdStartV13.VisitStackAuxiliaryFreshConsumer (sourceLog sourceScore)
open ColdStartV13.VisitStackLocalLagLift (mark)
open ColdStartV13.VisitStackFullSourceLaw (rawLog)
open ColdStartV13.VisitNativeArrayBilinear (G array_covector)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitGainNativeSpare (read_atom)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open scoped BigOperators RealInnerProductSpace ContDiff Gradient
noncomputable section

variable {d h p m n : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "T" n:max => Tape X n
local notation "S" m:max => State d m
local notation "root" => slot (p:=p) (h:=h) none
local notation "sp" => Fin.last (physicalCount p h+size p h)

/-- Actual s=0 keeps only the attenuated spare. Here the entire scheduled
physical prefix, not just the newly fitted pair, has zero likelihood coefficient. -/
theorem zero_length_off (ζ : Reduction p (h+1)) (q : ℝ) (j : Fin (M p h))
    (hj : j≠sp) : column ζ 0 q j=0 := by
  revert hj
  refine Fin.lastCases ?_ (fun a _=>?_) j
  · exact fun h=> (h rfl).elim
  · simp [column,observedColumn,scaledSpare,spareCompletion,physicalCoeffs,retained,
      Fin.castSucc_ne_last]

def zeroReduction : Icc (0:ℝ) 1 := ⟨0,by norm_num,by norm_num⟩

/-- Uniform ζ=0 kills all chronological local components but does not
remove the original physical root coefficient when s may be positive. -/
theorem zero_reduction_off (hg : 1≤p) (ζ : Reduction p (h+1)) {s q : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q)
    (j : Fin (M p h)) (hj : j≠root) (ha : j≠sp) :
    column (scaledReduction ζ zeroReduction) s q j=0 := by
  have he := (V0808GainNativeTangents.auxiliary hg ζ hs hq zeroReduction).2.1
  rw [←he]
  change compactPath q (uniformRetained ζ s) 0 j=0
  revert hj ha
  refine Fin.lastCases ?_ (fun a ha _=>?_) j
  · intro _ hne
    exact (hne rfl).elim
  · have hn : body (p:=p) (h:=h) a≠0 := by
      intro h0
      apply ha
      apply (select (p:=p) (h:=h)).injective
      rw [select_cast,h0,select_root]
      exact Fin.ext rfl
    have hzero (i : Fin (Total p (h+1))) (hi : i≠0) : uniformRetained ζ s 0 i=0 := by
      revert hi
      refine Fin.cases ?_ (fun k _=>?_) i
      · intro hn
        exact (hn rfl).elim
      · simp only [uniformRetained,Fin.cases_succ,zero_mul]
    rw [compactPath,select_cast,full,Fin.lastCases_castSucc,hzero _ hn,zero_div]

/-- Every native raw atom at a zero column is killed by the true
relative likelihood's raw covector. This does not condition on the
posterior projection or replace the ambient Gaussian coordinate. -/
theorem atom_zero (μ : Measure X) [IsProbabilityMeasure μ]
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z)
    (b : Fin m→ℝ) (y : S m) (j : Fin m) (hj : b j=0) (w : X) :
    fderiv ℝ (rawLog μ (raw k b)) y (atom j w)=0 := by
  let f := rawLog μ (raw k b)
  have h := array_covector f y (atom j w).2
  change ⟪G f y,(atom j w).2⟫_ℝ=fderiv ℝ f y (atom j w) at h
  rw [←h]
  change ⟪G (rawLog μ (raw k b)) y,(atom j w).2⟫_ℝ=0
  rw [V0808GainBookHilbertPoint.raw_array μ k hk hkP b y,
    ← (lift (d:=d) b).adjoint_inner_right,read_atom b j w,hj,zero_smul,inner_zero_right]

/-- The actual last W/G covector is exactly zero if these two physical
labels are absent in the column. The remaining log covector need not be zero. -/
theorem tail_zero (μ : Measure X) [IsProbabilityMeasure μ]
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z)
    (b : Fin m→ℝ) (y : S m) (r : Slots m n) (w g : Fin m)
    (hw : b w=0) (hg : b g=0) :
    rawTail ((fderiv ℝ (rawLog μ (raw k b)) y).comp
      ((Slots.next r w g).fill (d:=d)))=0 := by
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ (rawLog μ (raw k b)) y (r.fill (0:T n)+(atom w v.1+atom g v.2))=0
  rw [map_zero,zero_add,map_add,atom_zero μ k hk hkP b y w hw v.1,
    atom_zero μ k hk hkP b y g hg v.2,add_zero]

/-- At zero length the true root array covector is zero as well.
The root position covector is not discarded. -/
theorem root_array_zero (μ : Measure X) [IsProbabilityMeasure μ]
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z)
    (b : Fin m→ℝ) (y : S m) (i : Fin m) (hi : b i=0) :
    ((fderiv ℝ (rawLog μ (raw k b)) y).comp ((Slots.root i).fill (d:=d))).comp
      (ContinuousLinearMap.inr ℝ X X)=0 := by
  ext1 v
  exact atom_zero μ k hk hkP b y i hi v

/-- The genuine fresh-donor score is exactly the append mark when the
literal last raw covector vanishes. Reference heats still include r,g₁,g₂. -/
theorem pair_mark_zero (μ : Measure X) (r g₁ g₂ : ℝ) (θ : X→B≃ᵐB) (w : X×B) :
    pairMark μ r g₁ g₂ θ w (0:B→L[ℝ]ℝ)=sourceScore μ r g₁ g₂ θ w := by
  simp only [pairMark,mark,sourceScore,zero_comp,add_zero]
  rfl

/-- One exact telescoping position test. The final term is precisely
the same fixed-centre fresh donor, not a bound for the whole book or for
a fit selected after s or ζ. -/
theorem append_fresh_position (μ : Measure X)
    (P : Program X n) (R : Radii n) {r : ℝ} (hr : 0<r)
    (a b g₁ g₂ : ℝ) (f : X×B→B) (θ : X→B≃ᵐB)
    (v : T (n+1)) (hv : v.2=0) (w : X×B)
    (m₀ : ReadIdx n→X) (q : B→L[ℝ]ℝ) (hq : q=0) :
    (∑ i,⟪appendMarks m₀ (pairPaid r (pairMark μ r g₁ g₂ θ w q)) i,
      takeRead i (scaleReads (R.append r hr) (read (.block P a b f) v))⟫_ℝ)=
      (∑ i,⟪m₀ i,takeRead i (scaleReads R (read P v.1))⟫_ℝ)+
        sourceScore μ r g₁ g₂ θ w (center P v.1,0) := by
  simpa only [hq,pair_mark_zero,hv] using
    (append_test P R hr a b f v m₀ (pairMark μ r g₁ g₂ θ w q))


end
end ColdStartV13.V0808GainChronologicalAnchorRead
#assert_standard_axioms ColdStartV13.V0808GainChronologicalAnchorRead.zero_length_off
#assert_standard_axioms ColdStartV13.V0808GainChronologicalAnchorRead.zero_reduction_off
#assert_standard_axioms ColdStartV13.V0808GainChronologicalAnchorRead.tail_zero
#assert_standard_axioms ColdStartV13.V0808GainChronologicalAnchorRead.root_array_zero
#assert_standard_axioms ColdStartV13.V0808GainChronologicalAnchorRead.pair_mark_zero
#assert_standard_axioms ColdStartV13.V0808GainChronologicalAnchorRead.append_fresh_position
#print axioms ColdStartV13.V0808GainChronologicalAnchorRead.append_fresh_position
