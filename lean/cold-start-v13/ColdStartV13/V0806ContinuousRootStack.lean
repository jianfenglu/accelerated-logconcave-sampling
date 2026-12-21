import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0806SignedAmbientJets
import ColdStartV13.VisitLiteralTimeVelocity
import ColdStartV13.V0806NativeStackTransfer
import ColdStartV13.V0806ChronologicalFirst
import ColdStartV13.V0806ChronologicalRegularity
import ColdStartV13.VisitStackWholeTreePhysicalWRootTable
import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw

/-! Whole-array W and its frozen Hilbert--Schmidt derivative on the
continuously moving initial chart, before taking any clock averages. -/
namespace ColdStartV13.V0806ContinuousRootStack
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitStackProgramRoutes (Reads)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackPureGlobalFirst (DiscreteH)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.VisitStackDiscreteCurvatureUnique (discreteH_unique)
open ColdStartV13.VisitStackPhysicalJetField (nativeRead)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitTerminalAllNodeTape (B source)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.ComparisonPhysicalDraws (Input comparisonZ)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitCoefficientTableSelection (root_le)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitStackHstarNumerics (commonPrice)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.GibbsCurvature
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- At a primitive root, the position readout alone is insufficient at
time zero; the realised constructor identifies the momentum itself. -/
private theorem root_row {p : ℕ} {q L t : ℝ} (F : ComparisonTableTree.Frame p q L X) (hp : 1≤p)
    (b : X×X→X) (h : VisitStackNativeLeaves.Realized F hp .root (.root t b)) :
    ∀ w : X×X,b w=VisitRootMomentumInverse.initialMomentumAt F hp ((2*t,w.1),w.2) := by
  cases h with
  | root v hv f hf =>
    intro w
    rw [show 2*(v/2)=v by ring]
    exact hf w

private theorem full_root {m : ℕ} (j : Fin m) (hr : (Slots.root j).rows.Nodup)
    (D : Data d) (t : ℝ) (b : X×X→X) (e : Tape X 0≃Tape X 0)
    (hR : VisitStackNativeLeaves.Realized D.frame D.p1 .root (.root t b))
    (he : ∀ y,e y=VisitStackScaledPath.chart (.root t b) y) (y : State d m) :
    fitted (.root j) hr e y=VisitLiteralTimeVelocity.chartT D.frame D.p1 (lift (VisitSparePhysical.basis j)) (t,y) := by
  let R := lift (d:=d) (VisitSparePhysical.basis j)
  let z := ComparisonPhysicalDraws.readBlock j y.2
  have hread : R.adjoint y.2=z := V0806SignedAmbientJets.adjoint_read _ _
  let ee : X×X→X×X := fun v=>e v
  have he' (v : X×X) : ee v=(v.1,b v) := he v
  change y + (Slots.root j).fill (ee (y.1,z)-(y.1,z)) =
    (y.1,y.2+R (VisitRootMomentumInverse.initialMomentumAt D.frame D.p1 ((2*t,y.1),R.adjoint y.2)-R.adjoint y.2))
  calc
    _ = y + (Slots.root j).fill ((y.1,b (y.1,z))-(y.1,z)) :=
      congrArg (fun v : X×X=>y+(Slots.root j).fill (v-(y.1,z))) (he' (y.1,z))
    _ = _ := by
      apply Prod.ext
      · change y.1+(y.1-y.1)=y.1
        simp
      · change y.2+R (b (y.1,z)-z)=y.2+R
          (VisitRootMomentumInverse.initialMomentumAt D.frame D.p1 ((2*t,y.1),R.adjoint y.2)-R.adjoint y.2)
        rw [hread,root_row D.frame D.p1 b hR]

set_option maxHeartbeats 900000 in
theorem actual (D : Data d) (height : D.H=h+1) {t : ℝ} (ht : t∈Icc 0 (1/2)) :
    let r : Slots (M D.p h) 0 := .root (slot none)
    let hr : r.rows.Nodup := List.nodup_singleton _
    ∃ (b : X×X→X) (e : Tape X 0≃Tape X 0),
      (∀y,e y=VisitStackScaledPath.chart (.root t b) y) ∧ ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧
      (∀ g₁ g₂ (z : Input D.p (h+1) d), rootReadout D.frame g₁ g₂ (2*t) z=
        z.1.1+t • (e (z.1.1,comparisonZ g₁ g₂ z)).2) ∧
      (∀ y,fitted r hr e y=VisitLiteralTimeVelocity.chartT D.frame D.p1
        (lift (VisitSparePhysical.basis (slot none))) (t,y)) ∧
      V0806ChronologicalRegularity.Regular (fitted r hr e) ∧
      V0806ChronologicalFirst.First D r .root (fitted r hr e) ∧
      ∀ (choice : D.ClockChoice) (x z : X) (y : ArraySpace (Total D.p D.H+1) d)
        (b₀ : Fin (M D.p h)→ℝ) {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X),
        let raw := take height (x,y)
        let C := fitted r hr e
        let W := fun a : X=>dArray C (C.symm (a,(C raw).2)) (lift b₀ z)-lift b₀ z
        let s := assignedRadius r .root
        let hs := fun j=>(assignedRadius_pos r .root j).ne'
        let S := weighted t (fun j=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x j y z))
        ENNReal.ofReal (‖dArray C raw (lift b₀ z)-lift b₀ z‖^2+
          hsSq basis (fderiv ℝ (fun a=>scale s hs (W a)) x)) ≤
          ENNReal.ofReal (2*commonPrice D.q D.a*(∑j,(b₀ j)^2))*S := by
  intro r hr
  let μ := gibbs (scaledPotential D.U D.a)
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable D.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le D.hk)) D.hsc D.hU.continuous D.x₀ D.hmode))
  have hA : 90≤D.A := by have := D.hA; omega
  obtain ⟨b,e,_,hReal,hFib,hP,hWeight,hSmall,hMix,_,heD,heI,he,hRead⟩ :=
    VisitStackOriginalInitialGeometry.actual (depth:=h) hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip
      D.x₀ D.hmode t ht μ
  let P : Program X 0 := .root t b
  obtain ⟨H,hDisc,hTest⟩ := V0806NativeStackTransfer.actual D (Nat.zero_le D.k) .root P
    hReal hFib hP trivial hWeight hSmall hMix r hr e he heD heI
  refine ⟨b,e,he,heD,heI,hRead,full_root (slot none) hr D t b e hReal he,V0806ChronologicalRegularity.actual D .root P hReal r hr e he,
    V0806ChronologicalFirst.actual D height (Nat.zero_le D.k) .root P
    hFib trivial hWeight hSmall hMix r hr e he heD heI,?_⟩
  intro choice x z y b₀ I iI basis raw C W s hs S
  let V := H (nativeRead .root P (x,selectArray r raw.2)) z
  let Q := 2*commonPrice D.q D.a*(∑j,(b₀ j)^2)
  have hQ : 0≤Q := by dsimp only [Q,commonPrice]; have := D.pars.1; have := D.frame.q_pos; positivity
  have hAll : ‖dArray C raw (lift b₀ z)-lift b₀ z‖^2+
      hsSq basis (fderiv ℝ (fun a=>scale s hs (W a)) x)≤Q*V := hTest x raw.2 z b₀ basis
  let w := draw 0 0 (pack D.p h d raw)
  have hRaw : source 0 0 w=pack D.p h d raw := realized 0 0 _
  have hw : comparisonZ 0 0 w=(r.pack raw).2 := congrArg (fun a : B D.p h d=>a.1.2) hRaw
  have hy := congrArg (fun v : X×X=>v.2) (select_pair r raw.1 raw.2)
  change (r.pack raw).2=selectArray r raw.2 at hy
  have hRead' : nativeRead .root P (x,selectArray r raw.2)=(w.1.1,comparisonZ 0 0 w) :=
    (VisitStackNativeReadAddress.routed_eq .root P _ _).trans (Prod.ext rfl (hy.symm.trans hw.symm))
  have hCanon : DiscreteH D.frame μ .root (fun a z=>initialGram D.frame μ a z z) := .root
  have hV : ENNReal.ofReal V≤S := by
    dsimp only [V]
    rw [hRead',discreteH_unique D.frame μ hDisc hCanon]
    change ENNReal.ofReal (initialGram D.frame μ (w.1.1,comparisonZ 0 0 w) z z)≤_
    have hAt : initialGram D.frame μ (w.1.1,comparisonZ 0 0 w) z z=
        ∑j : ClockScheduledTableAddresses.Root D.p,VisitCoefficientRetainedRows.row D t choice x (VisitCoefficientSourceAddresses.root D j) y z :=
      VisitStackOriginalInitialCurvatureBank.actual D height t choice 0 0 x z y
    rw [hAt,
      ENNReal.ofReal_sum_of_nonneg (fun a _=>VisitCoefficientRetainedRows.nonneg D ht choice _ _ _ _)]
    exact root_le D t (fun j => ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x j y z))
  exact (ENNReal.ofReal_le_ofReal hAll).trans ((ENNReal.ofReal_mul hQ).trans_le
    (mul_le_mul_of_nonneg_left hV zero_le))

#print axioms actual
end
end ColdStartV13.V0806ContinuousRootStack

#assert_standard_axioms ColdStartV13.V0806ContinuousRootStack.actual
