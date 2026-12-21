import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectFromZeroScalar
import ColdStartV13.V0808DirectLeadingWindowPhysical
import ColdStartV13.V0808DirectActualPoint
/-! Reconstruct the physical signed remainder at each legal precision and
actual sampled length, on the original pushed source law at arbitrary height.
The only analytic input in this fixed-fibre lemma is the actual raw fibre
absolute cost, supplied a.e. by the joint-price theorem. -/
namespace ColdStartV13.V0808DirectFixedRemainderMean
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.V0808InitialHEBRootProduct (rootOnly zeroLocal)
open ColdStartV13.V0808DirectNativeKernel (Param β e)
open ColdStartV13.V0808DirectLeadingSignedL1 (reads)
open ColdStartV13.V0808DirectNativeProject (native)
open ColdStartV13.V0808DirectPhysicalBorel (perturbation clipped clipClock perturbation_meas)
open ColdStartV13.V0808DirectCurvatureYoung (pair)
open ColdStartV13.V0808DirectTapeFields (render)
open ColdStartV13.V0808DirectSharpNativeRay (inputs)
open ColdStartV13.V0808DirectFromZeroScalar (remainder)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitTerminalCharts (clip_eq)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => X×(X×X)

def cross (C : Data d) (t s : ℝ) (r : Q) : ℝ :=
  pair C (clipClock t) r (perturbation C (clipped (t,((s,r.1),r.2))))

theorem cross_meas (C : Data d) (t s : ℝ) : Measurable (cross C t s) := by
  let U : Q→ℝ×((ℝ×X)×(X×X)) := fun r=>(t,((s,r.1),r.2))
  let F : Q→(ℝ×Q)×X := fun r=>((t,r),perturbation C (clipped (U r)))
  let G : (ℝ×Q)×X→ℝ := fun a=>pair C (clipClock a.1.1) a.1.2 a.2
  have hU : Measurable U :=
    measurable_const.prodMk ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hf : Measurable F := (measurable_const.prodMk measurable_id).prodMk ((perturbation_meas C).comp hU)
  have hg : Measurable G := (V0808DirectBilinearCts.crossed C).measurable
  change Measurable (G ∘ F)
  exact hg.comp hf

set_option maxHeartbeats 1200000 in
theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    (t : ℝ) {p : ℝ} (hp : 10≤p) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    let n := (paddedRows C.p H nw g₁ g₂).length
    let ζ : Fin n→ℝ := rootOnly
    let b := observedColumn (spareCompletion (reduced (paddedCoeff C.p H nw g₁ g₂) ζ))
      (Fin.last n) (precisionGain p)
    let k := likelihood C depth ξ hist step p
    let μ := rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ p
    let s := sampleLength (1/16) g₁ g₂
    let ζ₀ := zeroLocal C.p C.H
    let F := remainder C Λ ζ₀
    V0808DirectFibreTonelli.raw C Λ ζ₀ (fun a=>ENNReal.ofReal |F a|) ((t,s),p)≠⊤ →
    ∀ E : State d (n+1)≃State d (n+1),Continuous E→Continuous E.symm→
      let Γ := μ.map E
      let old := fun y : State d (n+1)=>((E.symm y).1,(readBlock 0 (E.symm y).2,
        momentum k (precisionGain p) (rawRead b (E.symm y))))
      Integrable (cross C t s ∘ old) Γ ∧
        (∫y,cross C t s (old y) ∂Γ)=native C Λ ζ₀ F ((t,s),p) := by
  intro Λ n ζ b k μ s ζ₀ F hFin E hE hi Γ old
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  let Y := ArraySpace (Total C.p C.H+1) d
  let q := fun x : X=>((s,x),p)
  let ν := fun x : X=>(sourceRetainedJoint (Λ.condKernel x)
    (axis (β (q x)) (e C ζ₀ (q x))) (β (q x))).fst
  let nread := fun z : X×Y=>reads C Λ ζ₀ ((0,q z.1),z.2)
  have hs : s∈Icc (0:ℝ) (1/16) := VisitGaussianDirection.sampleLength_small g₁ g₂
  have hslot : ((0:Fin (Total C.p C.H)).castSucc : Fin (Total C.p C.H+1))=0 := Fin.ext (by simp)
  have hread (x : X) (y : Y) : F ((t,q x),y)=cross C t s (nread (x,y)) := by
    dsimp only [F,remainder,render,cross,inputs,nread,reads,q,V0808DirectNativeKernel.s,V0808DirectNativeKernel.x]
    rw [hslot,clip_eq hs]
  have h0 : (∫⁻ x,∫⁻y,ENNReal.ofReal |cross C t s (nread (x,y))| ∂ν x ∂Λ.fst)≠⊤ := by
    unfold V0808DirectFibreTonelli.raw at hFin
    change (∫⁻ x,∫⁻y,ENNReal.ofReal |F ((t,q x),y)| ∂ν x ∂Λ.fst)≠⊤ at hFin
    simpa only [hread] using hFin
  obtain ⟨hI,hEq⟩ := V0808DirectFixedNativeMean.actual C depth hξ hist step H nw time g₁ g₂
    paths hpaths hp E hE hi (cross C t s) (cross_meas C t s) h0
  refine ⟨hI,hEq.trans ?_⟩
  change (∫x,∫y,cross C t s (nread (x,y)) ∂ν x ∂Λ.fst)=∫x,∫y,F ((t,q x),y) ∂ν x ∂Λ.fst
  simp only [hread]
end
end ColdStartV13.V0808DirectFixedRemainderMean
#assert_standard_axioms ColdStartV13.V0808DirectFixedRemainderMean.cross_meas
#assert_standard_axioms ColdStartV13.V0808DirectFixedRemainderMean.actual
#print axioms ColdStartV13.V0808DirectFixedRemainderMean.actual
/-! Genuine pre-bracket bound: the canonical signed representative is a.e.
the actual old padded-law expectation for EVERY height/draw producing the
physical length, at that same t and p. No fibre-integrability assumption. -/
namespace ColdStartV13.V0808DirectWindowFidelity
open Set MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.V0808InitialHEBRootProduct (rootOnly zeroLocal)
open ColdStartV13.V0808DirectNativeProject (native window)
open ColdStartV13.V0808DirectFixedRemainderMean (cross)
open ColdStartV13.V0808DirectScalarAbsorption (polynomial budget)
open ColdStartV13.V0808DirectLeadingWindow (written)
open ColdStartV13.V0808DirectFromZeroScalar (remainder)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.OuterTableColumns (bracketMeasure)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)

set_option maxHeartbeats 1200000 in
theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step : ℕ) (u : C.ClockChoice)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤→ ∀ (Ipos : ℝ≥0∞),Ipos≠⊤→
    let ζ₀ := zeroLocal C.p C.H
    let S0 := ∫⁻ t in Icc (0:ℝ) (1/2),V0808DirectLeafAverage.actualAvg C step Λ (fun _=>V0808DirectPhysicalSquarePrice.scoreEnergy C t Λ ζ₀ 0)
    let D0 := ∫⁻ t in Icc (0:ℝ) (1/2),V0808DirectLeafAverage.actualAvg C step Λ (fun _=>V0808DirectPhysicalSquarePrice.deltaEnergy C t Λ ζ₀ 0)
    S0+D0≤ENNReal.ofReal ((V0808DirectScalarAbsorption.base C)⁻¹^4) →
    let F := remainder C Λ ζ₀
    let A := native C Λ ζ₀ F
    Integrable A (window C step) ∧
      (∫w,|A w| ∂window C step) ≤ max (2*(polynomial C).toReal) 32*Real.sqrt C.a*
       ((budget C step Λ ν Ipos).toReal+(written C step u Λ ζ₀).toReal) ∧
      ∀ᵐ w ∂window C step, w.1.1∈I ∧ 10≤w.2 ∧
       ∀ (H nw time : ℕ) (g₁ g₂ : ℝ),sampleLength (1/16) g₁ g₂=w.1.2 →
       ∀ (paths : Fin nw→List (Edge C.p)),Function.Injective paths →
       let n := (paddedRows C.p H nw g₁ g₂).length
       let ζ : Fin n→ℝ := rootOnly
       let b := observedColumn (spareCompletion (reduced (paddedCoeff C.p H nw g₁ g₂) ζ))
         (Fin.last n) (precisionGain w.2)
       let k := likelihood C depth ξ hist step w.2
       let μ := rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ w.2
       ∀ E : State d (n+1)≃State d (n+1),Continuous E→Continuous E.symm→
       let Γ := μ.map E
       let old := fun y : State d (n+1)=>((E.symm y).1,(readBlock 0 (E.symm y).2,
         momentum k (precisionGain w.2) (rawRead b (E.symm y))))
       Integrable (cross C w.1.1 w.1.2 ∘ old) Γ ∧
         (∫y,cross C w.1.1 w.1.2 (old y) ∂Γ)=A w := by
  intro Λ hKL Ipos hIpos ζ₀ S0 D0 h0 F A
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  obtain ⟨hF,⟨M,hM,hI⟩,hA,hPrice⟩ := V0808DirectFromZeroScalar.actual C step u Λ ν hKL Ipos hIpos ζ₀ h0
  refine ⟨hA,hPrice,?_⟩
  let a := volume.restrict I
  let l := law d step
  let π := bracketMeasure (C.L:ℝ)
  let : SFinite l := by unfold l law;infer_instance
  let : SFinite π := by unfold π bracketMeasure;infer_instance
  have ht : ∀ᵐ t ∂a,t∈I := ae_restrict_mem measurableSet_Icc
  have htp : ∀ᵐ z ∂a.prod l,z.1∈I :=
    (Measure.quasiMeasurePreserving_fst (μ:=a) (ν:=l)).ae ht
  have hTime : ∀ᵐ z ∂window C step,z.1.1∈I :=
    (Measure.quasiMeasurePreserving_fst (μ:=a.prod l) (ν:=π)).ae htp
  have hP : ∀ᵐ z ∂window C step,10≤z.2 :=
    (Measure.quasiMeasurePreserving_snd (μ:=a.prod l) (ν:=π)).ae
      ((V0808OldBracketL1.support C.L).mono (fun _ hz=>hz.1.le))
  have hFibre := V0808DirectFibreTonelli.finite_ae C step Λ ζ₀ M hM F hF hI
  filter_upwards [hTime,hP,hFibre] with z ht hp hz
  refine ⟨ht,hp,?_⟩
  intro H nw time g₁ g₂ hs paths hpaths n ζ b k μ E hE hi Γ old
  have hz' : V0808DirectFibreTonelli.raw C Λ ζ₀ (fun a=>ENNReal.ofReal |F a|)
       ((z.1.1,sampleLength (1/16) g₁ g₂),z.2)≠⊤ := by simpa only [hs] using hz
  have hh := V0808DirectFixedRemainderMean.actual C depth hξ hist step H nw time g₁ g₂ paths hpaths
    z.1.1 hp hz' E hE hi
  simpa only [hs] using hh
end
end ColdStartV13.V0808DirectWindowFidelity
#assert_standard_axioms ColdStartV13.V0808DirectWindowFidelity.actual
#print axioms ColdStartV13.V0808DirectWindowFidelity.actual
/-! The direct part of the time integrand itself, not a surrogate: original Γ expectation,
inside the absolute value at each (t,s,p), before precision/clock/length integration. -/
namespace ColdStartV13.V0808DirectNativeWindowPure
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift lift_isometry)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitSparePhysical (basis basis_unit basis_adjoint observedColumn scaledSpare precisionGain)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitInitialReferencePDE (rdens initVel)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitFullArrayChart (replaceRow read_replaceRow positive_C2_density_of_chart)
open ColdStartV13.VisitNativeTraceRead (atom peek peek_atom)
open ColdStartV13.VisitTranslatedReferenceHessian (center hess)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff paddedCoeff_initial paddedCoeff_mass)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced reduced_mass)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitJointPairAdjoint (purePart)
open ColdStartV13.VisitRelativePairAdjoint (extra)
open ColdStartV13.VisitInitialPureCancellation (I Hvec)
open ColdStartV13.VisitLiteralTimeVelocity (fitted)
open ColdStartV13.FisherHeatPointwise (logDensity)
open ColdStartV13.V0808ClosedNativeChart (slice root)
open ColdStartV13.V0808ClosedNativeReference (logRef)
open ColdStartV13.V0808DirectCurvatureYoung (pair)
open ColdStartV13.V0808DirectPhysicalBorel (perturbation)
open ColdStartV13.V0808DirectPhysicalRows (lag)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.V0808OldPositionFisher (prior)
open ColdStartV13.ComparisonPhysicalDraws (readBlock readBlock_apply)
open Set MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.V0808InitialHEBRootProduct (rootOnly zeroLocal)
open ColdStartV13.V0808DirectNativeProject (native window)
open ColdStartV13.V0808DirectFixedRemainderMean (cross)
open ColdStartV13.V0808DirectScalarAbsorption (polynomial budget)
open ColdStartV13.V0808DirectLeadingWindow (written)
open ColdStartV13.V0808DirectFromZeroScalar (remainder)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.OuterTableColumns (bracketMeasure)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
def direct (C : Data d) (t p : ℝ) (H nw : ℕ) (g₁ g₂ : ℝ) (k : Joint X→ℝ) :
    let n := (paddedRows C.p H nw g₁ g₂).length
    (State d (n+1)≃State d (n+1)) → State d (n+1)→ℝ := by
  intro n E a
  let c := paddedCoeff C.p H nw g₁ g₂
  let ζ := fun i : Fin n=>if i.val=0 then (1:ℝ) else 0
  let η := reduced c ζ
  let β := precisionGain p
  let b := observedColumn (spareCompletion η) (Fin.last n) β
  let α := (Real.sqrt (β^2-∑i,(η i)^2))⁻¹
  let s := sampleLength (1/16) g₁ g₂
  let R := root (d:=d) (n:=n)
  let P := prior C
  let ρ := 1-t^2
  let y := E.symm a
  exact
      let L := fun z=>Real.log (obs E (raw k b) z/rdens P R t z)
      let δ := fun w : State d (n+1)=> -fitted C.frame C.p1 t (E.symm w).1 (R.adjoint (E.symm w).2)
            -gradient (logDensity P ρ) (center (t • R.adjoint) w)
      let Z := momentum k β (rawRead b y)
      let z := readBlock (0:Fin (n+1)) y.2
      let vel := fun w=>I R (δ w)
      let referenceVel := initVel (logDensity P ρ) R t
      let Q := fun i : Fin d=>((basisDir i,0):State d (n+1))
      let S := fun i : Fin d=>α • atom (Fin.last n) (basisDir i)
      (∑i : Fin d, (purePart L (rdens P R t) vel (Q i) 0 (S i) 0 a
        -extra L referenceVel (Q i) (S i) a))-
        s*pair C t (y.1,(z,Z)) Z

set_option maxHeartbeats 1200000 in
theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step : ℕ) (u : C.ClockChoice)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤→ ∀ (Ipos : ℝ≥0∞),Ipos≠⊤→
    let ζ₀ := zeroLocal C.p C.H
    let S0 := ∫⁻ t in Icc (0:ℝ) (1/2),V0808DirectLeafAverage.actualAvg C step Λ (fun _=>V0808DirectPhysicalSquarePrice.scoreEnergy C t Λ ζ₀ 0)
    let D0 := ∫⁻ t in Icc (0:ℝ) (1/2),V0808DirectLeafAverage.actualAvg C step Λ (fun _=>V0808DirectPhysicalSquarePrice.deltaEnergy C t Λ ζ₀ 0)
    S0+D0≤ENNReal.ofReal ((V0808DirectScalarAbsorption.base C)⁻¹^4) →
    let F := remainder C Λ ζ₀
    let A := native C Λ ζ₀ F
    Integrable A (window C step) ∧
      (∫w,|A w| ∂window C step) ≤ max (2*(polynomial C).toReal) 32*Real.sqrt C.a*
       ((budget C step Λ ν Ipos).toReal+(written C step u Λ ζ₀).toReal) ∧
      ∀ᵐ w ∂window C step, w.1.1∈Icc (0:ℝ) (1/2) ∧ 10≤w.2 ∧
       ∀ (H nw time : ℕ) (g₁ g₂ : ℝ),sampleLength (1/16) g₁ g₂=w.1.2 →
       ∀ (paths : Fin nw→List (Edge C.p)),Function.Injective paths →
       let n := (paddedRows C.p H nw g₁ g₂).length
       let ζ : Fin n→ℝ := rootOnly
       let k := likelihood C depth ξ hist step w.2
       let μ := rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ w.2
       ∀ E : State d (n+1)≃State d (n+1), (∀y,E y=slice C w.1.1 y) →
       let Γ := μ.map E
       let f := direct C w.1.1 w.2 H nw g₁ g₂ k E
       Integrable f Γ ∧ (∫y,f y ∂Γ)=A w := by
  intro Λ hKL Ipos hIpos ζ₀ S0 D0 h0 F A
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  obtain ⟨ha,hb,hf⟩ := V0808DirectWindowFidelity.actual C depth hξ hist step u ν hKL Ipos hIpos h0
  refine ⟨ha,hb,?_⟩
  filter_upwards [hf] with w hw
  obtain ⟨ht,hp,hfibre⟩ := hw
  refine ⟨ht,hp,?_⟩
  intro H nw time g₁ g₂ hs paths hpaths n ζ k μ E he Γ f
  obtain ⟨eqv,hE⟩ := V0808ClosedNativeChart.smooth (n:=n) C
  obtain ⟨heq,hEC,hEI⟩ := hE _ ht
  have hEqv : E=eqv w.1.1 := Equiv.ext (fun a=>(he a).trans (heq a).symm)
  rw [←hEqv] at hEC hEI
  have hk := (V0808CanonicalOldLikelihood.actual C.frame depth hξ hist step).2 w.2 hp
  let b := observedColumn (spareCompletion (reduced (paddedCoeff C.p H nw g₁ g₂) ζ))
    (Fin.last n) (precisionGain w.2)
  let old := fun y : State d (n+1)=>((E.symm y).1,(readBlock 0 (E.symm y).2,
         momentum k (precisionGain w.2) (rawRead b (E.symm y))))
  obtain ⟨hI,hm⟩ := hfibre H nw time g₁ g₂ hs paths hpaths E hEC.continuous hEI.continuous
  have hfun : f=cross C w.1.1 w.1.2 ∘ old := by
    funext a
    have hx := V0808DirectActualPoint.actual C ht hp H nw g₁ g₂ k hk.1 hk.2.1 E he (E.symm a)
    dsimp only at hx
    rw [E.apply_symm_apply] at hx
    let q : V0808DirectPhysicalBorel.TestParam d := (w.1.1,((w.1.2,(old a).1),(old a).2))
    have hq : q.1∈Icc (0:ℝ) (1/2) := ht
    have hq' := V0808DirectPhysicalBorel.clipped_eq q hq
    change f a = pair C (V0808DirectPhysicalBorel.clipClock w.1.1) (old a) (perturbation C (V0808DirectPhysicalBorel.clipped q))
    rw [V0808DirectPhysicalBorel.clipClock_eq ht,hq']
    change f a = pair C w.1.1 (old a) (perturbation C (w.1.1,((w.1.2,(old a).1),(old a).2)))
    rw [←hs]
    exact hx
  rw [hfun]
  exact ⟨hI,hm⟩
end
end ColdStartV13.V0808DirectNativeWindowPure
#assert_standard_axioms ColdStartV13.V0808DirectNativeWindowPure.actual
#print axioms ColdStartV13.V0808DirectNativeWindowPure.actual
/-! The direct part of the time integrand itself, not a surrogate: original Γ expectation,
inside the absolute value at each (t,s,p), before precision/clock/length integration. -/
namespace ColdStartV13.V0808DirectOriginalClockConditional
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift lift_isometry)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitSparePhysical (basis basis_unit basis_adjoint observedColumn scaledSpare precisionGain)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitInitialReferencePDE (rdens initVel)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitFullArrayChart (replaceRow read_replaceRow positive_C2_density_of_chart)
open ColdStartV13.VisitNativeTraceRead (atom peek peek_atom)
open ColdStartV13.VisitTranslatedReferenceHessian (center hess)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff paddedCoeff_initial paddedCoeff_mass)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced reduced_mass)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitJointPairAdjoint (purePart)
open ColdStartV13.VisitRelativePairAdjoint (extra)
open ColdStartV13.VisitInitialPureCancellation (I Hvec)
open ColdStartV13.VisitLiteralTimeVelocity (fitted)
open ColdStartV13.FisherHeatPointwise (logDensity)
open ColdStartV13.V0808ClosedNativeChart (slice root)
open ColdStartV13.V0808ClosedNativeReference (logRef)
open ColdStartV13.V0808DirectCurvatureYoung (pair)
open ColdStartV13.V0808DirectPhysicalBorel (perturbation)
open ColdStartV13.V0808DirectPhysicalRows (lag)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.V0808OldPositionFisher (prior)
open ColdStartV13.ComparisonPhysicalDraws (readBlock readBlock_apply)
open Set MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.V0808InitialHEBRootProduct (rootOnly zeroLocal)
open ColdStartV13.V0808DirectNativeProject (native window)
open ColdStartV13.V0808DirectFixedRemainderMean (cross)
open ColdStartV13.V0808DirectScalarAbsorption (polynomial budget)
open ColdStartV13.V0808DirectLeadingWindow (written)
open ColdStartV13.V0808DirectFromZeroScalar (remainder)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.V0808DirectNativeWindowPure (direct)
open ColdStartV13.V0808DirectLeadingPhysicalMean (lead)
open ColdStartV13.V0808DirectNativeLeadingExact (signed)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
def pureClock (C : Data d) (t p : ℝ) (H nw : ℕ) (g₁ g₂ : ℝ) (k : Joint X→ℝ) :
    let n := (paddedRows C.p H nw g₁ g₂).length
    (State d (n+1)≃State d (n+1)) → State d (n+1)→ℝ := by
  intro n E a
  let c := paddedCoeff C.p H nw g₁ g₂
  let ζ := fun i : Fin n=>if i.val=0 then (1:ℝ) else 0
  let η := reduced c ζ
  let β := precisionGain p
  let b := observedColumn (spareCompletion η) (Fin.last n) β
  let α := (Real.sqrt (β^2-∑i,(η i)^2))⁻¹
  let R := root (d:=d) (n:=n)
  let P := prior C
  let ρ := 1-t^2
  exact
      let L := fun z=>Real.log (obs E (raw k b) z/rdens P R t z)
      let δ := fun w : State d (n+1)=> -fitted C.frame C.p1 t (E.symm w).1 (R.adjoint (E.symm w).2)
            -gradient (logDensity P ρ) (center (t • R.adjoint) w)
      let vel := fun w=>I R (δ w)
      let referenceVel := initVel (logDensity P ρ) R t
      let Q := fun i : Fin d=>((basisDir i,0):State d (n+1))
      let S := fun i : Fin d=>α • atom (Fin.last n) (basisDir i)
      (∑i : Fin d, (purePart L (rdens P R t) vel (Q i) 0 (S i) 0 a
        -extra L referenceVel (Q i) (S i) a))

set_option maxHeartbeats 1200000 in
theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step : ℕ) (u : C.ClockChoice)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤→ ∀ (Ipos : ℝ≥0∞),Ipos≠⊤→
    let ζ₀ := zeroLocal C.p C.H
    let S0 := ∫⁻ t in Icc (0:ℝ) (1/2),V0808DirectLeafAverage.actualAvg C step Λ (fun _=>V0808DirectPhysicalSquarePrice.scoreEnergy C t Λ ζ₀ 0)
    let D0 := ∫⁻ t in Icc (0:ℝ) (1/2),V0808DirectLeafAverage.actualAvg C step Λ (fun _=>V0808DirectPhysicalSquarePrice.deltaEnergy C t Λ ζ₀ 0)
    S0+D0≤ENNReal.ofReal ((V0808DirectScalarAbsorption.base C)⁻¹^4) →
    let F := remainder C Λ ζ₀
    let A := fun w=>native C Λ ζ₀ F w + native C Λ ζ₀ (signed C Λ ζ₀) w
    Integrable A (window C step) ∧
      (∫w,|A w| ∂window C step) ≤ (written C step u Λ ζ₀).toReal + max (2*(polynomial C).toReal) 32*Real.sqrt C.a*
       ((budget C step Λ ν Ipos).toReal+(written C step u Λ ζ₀).toReal) ∧
      ∀ᵐ w ∂window C step, w.1.1∈Icc (0:ℝ) (1/2) ∧ 10≤w.2 ∧
       ∀ (H nw time : ℕ) (g₁ g₂ : ℝ),sampleLength (1/16) g₁ g₂=w.1.2 →
       ∀ (paths : Fin nw→List (Edge C.p)),Function.Injective paths →
       let n := (paddedRows C.p H nw g₁ g₂).length
       let ζ : Fin n→ℝ := rootOnly
       let k := likelihood C depth ξ hist step w.2
       let μ := rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ w.2
       ∀ E : State d (n+1)≃State d (n+1), (∀y,E y=slice C w.1.1 y) →
       let Γ := μ.map E
       let f := pureClock C w.1.1 w.2 H nw g₁ g₂ k E
       Integrable f Γ ∧ (∫y,f y ∂Γ)=A w := by
  intro Λ hKL Ipos hIpos ζ₀ S0 D0 h0 F A
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  let G := native C Λ ζ₀ F
  let L := native C Λ ζ₀ (signed C Λ ζ₀)
  obtain ⟨hG,hR,hg⟩ := V0808DirectNativeWindowPure.actual C depth hξ hist step u ν hKL Ipos hIpos h0
  obtain ⟨hL,hB,hl⟩ := V0808DirectLeadingWindowPhysical.actual C depth hξ hist step u ν hKL
  have hI : Integrable A (window C step) := hG.add hL
  refine ⟨hI,?_,?_⟩
  · calc (∫w,|A w| ∂window C step) ≤ ∫w,|G w|+|L w| ∂window C step :=
          integral_mono hI.abs (hG.abs.add hL.abs) (fun w=>abs_add_le _ _)
         _ = (∫w,|G w| ∂window C step)+(∫w,|L w| ∂window C step) := integral_add hG.abs hL.abs
         _ ≤ _ := (add_le_add hR hB).trans_eq (add_comm _ _)
  · filter_upwards [hg,hl] with w hr hl'
    obtain ⟨ht,hp,hR⟩ := hr
    refine ⟨ht,hp,?_⟩
    intro H nw time g₁ g₂ hs paths hpaths n ζ k μ E he Γ f
    obtain ⟨h1,hi1⟩ := hR H nw time g₁ g₂ hs paths hpaths E he
    obtain ⟨eqv,hE⟩ := V0808ClosedNativeChart.smooth (n:=n) C
    obtain ⟨heq,hEC,hEI⟩ := hE _ ht
    have hEqv : E=eqv w.1.1 := Equiv.ext (fun a=>(he a).trans (heq a).symm)
    rw [←hEqv] at hEC hEI
    obtain ⟨h2,hi2⟩ := hl'.2.2 H nw time g₁ g₂ hs paths hpaths E hEC.continuous hEI.continuous
    let b := observedColumn (spareCompletion (reduced (paddedCoeff C.p H nw g₁ g₂) ζ))
      (Fin.last n) (precisionGain w.2)
    let old := fun y : State d (n+1)=>((E.symm y).1,(readBlock 0 (E.symm y).2,
         momentum k (precisionGain w.2) (rawRead b (E.symm y))))
    let err := direct C w.1.1 w.2 H nw g₁ g₂ k E
    let leading := lead C w.1.1 w.1.2 ∘ old
    have hf : f=err+leading := by
      funext a
      simp only [f,err,pureClock,direct,leading,lead,Function.comp_apply,Pi.add_apply,
        VisitTerminalCharts.clip_eq ht,←hs]
      exact (sub_add_cancel (_ : ℝ) _).symm
    rw [hf]
    exact ⟨h1.add h2,(integral_add h1 h2).trans (congrArg₂ (·+·) hi1 hi2)⟩
end
end ColdStartV13.V0808DirectOriginalClockConditional
#assert_standard_axioms ColdStartV13.V0808DirectOriginalClockConditional.actual
#print axioms ColdStartV13.V0808DirectOriginalClockConditional.actual
