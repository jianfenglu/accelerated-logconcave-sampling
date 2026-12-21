import ColdStartV13.VisitGainTimeInitialNativeDirectRead
import ColdStartV13.VisitGainTimeInitialDirectGeometry
import ColdStartV13.VisitGainTimeInitialRawObservable
import ColdStartV13.VisitFullArrayThirdChart

/-! The raw, padded original direct term in the actual time equation
has exactly the same positive expectation as the Hessian/lag test
on the original finite-p table. No bound on this equality is assumed. -/
namespace ColdStartV13.VisitGainTimeInitialDirectTransfer
open Set Filter MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitInitialEntropyJointTest (clipClock clipClock_eq)
open ColdStartV13.VisitGainTimeInitialDirectBorel
open ColdStartV13.VisitGainTimeInitialDirectGeometry
open ColdStartV13.VisitGainTimeInitialRawObservable
open ColdStartV13.VisitGainTimeInitialReadLaw (onlyRoot zeroLocal)
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitOuterArithmetic ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitRawLogPrice ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitComplementCoordinates
open ColdStartV13.RelativeDeBruijn ColdStartV13.FisherHeatPointwise
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitFiniteSparePair (Sdir coeff)
open ColdStartV13.VisitInitialPureCancellation (I Hvec)
open ColdStartV13.VisitTranslatedReferenceHessian (center hess)
open ColdStartV13.VisitInitialReferencePDE (rdens)
open ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitFullArrayChart (positive_C2_density_of_chart)
open ColdStartV13.VisitTestedScorePrice (reference_ratio)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitInitialRawMarkDerivative (rawZ)
open ColdStartV13.GaussianSobolev (basisDir)
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

/-- The actual pair writes two log terms whereas the physical score
bridge writes their ratio. Positivity comes from the named chart
and reference smooth-density receipts, not an assumed log identity. -/
theorem log_ident {m : ℕ} (P : Measure X) [IsProbabilityMeasure P]
    (R : X→L[ℝ]ArraySpace m d) {t : ℝ} (ht : 0<1-t^2)
    (e : State d m≃State d m) (hE : ContDiff ℝ 3 e) (hEi : ContDiff ℝ 3 e.symm)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hP : ∀y,0<k y) (b : Fin m→ℝ) :
    (fun y=>Real.log (obs e (raw k b) y)-Real.log (rdens P R t y))=
      fun y=>Real.log (obs e (raw k b) y / rdens P R t y) := by
  let : (vol d m).IsAddHaarMeasure := by unfold vol;infer_instance
  have h := VisitAmbientGainPDE.raw_jets k hk hP b
  have hs := positive_C2_density_of_chart (vol d m) e hE hEi (raw k b) h.1 h.2
  have hr := reference_ratio P ht (t • R.adjoint)
  funext y
  exact (Real.log_div (hs.2.2 y).ne' (hr.pos y).ne').symm

def directTest (C : Data d) (q : TestParam d) : ℝ≥0∞ :=
  ENNReal.ofReal |inner ℝ (HessRoot C q q.2.2.2) (HessRoot C q (perturbation C (clipped q)))|

theorem measurable_test (C : Data d) : Measurable (directTest C) := by
  have hz : Continuous (fun q : TestParam d=>q.2.2.2) := continuous_snd.snd.snd
  have hu := ((HessRoot_cont C).clm_apply hz).measurable
  have hEval : Continuous (fun q : (X→L[ℝ]X)×X=>q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hv := hEval.measurable.comp
    ((HessRoot_cont C).measurable.prodMk (perturbation_meas C))
  have hI : Measurable (fun q : TestParam d=>inner ℝ (HessRoot C q q.2.2.2)
      (HessRoot C q (perturbation C (clipped q)))) :=
    continuous_inner.measurable.comp (hu.prodMk hv)
  exact (continuous_abs.measurable.comp hI).ennreal_ofReal

theorem actual (C : Data d) {ξ : ℝ} (hξ : 0<ξ) (depth : ℕ) (history : ℕ→ℝ×ℝ)
    (jstep time : ℕ) (g₁ g₂ : ℝ) {p t : ℝ} (hp : 10≤p) (ht : t∈Ioo (0:ℝ) (1/2))
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y) :
    let Λ := phaseLaw C.frame depth ξ history (jstep+1)
    let n := (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    let β := precisionGain p
    let c := paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂
    let b := observedColumn (spareCompletion (reduced c onlyRoot)) (Fin.last n) β
    let α := coeff c onlyRoot p
    let s := sampleLength (1/16) g₁ g₂
    let e₀ := full β (retained C.p (h+1) (zeroLocal C.p (h+1)) s)
    let μ := rawLaw C.frame depth ξ history jstep (h+1) (Wn C.p h) time
      g₁ g₂ (paths C.p h) onlyRoot p
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
    (momentumObservedLaw Λ β (√(1-β^2))).map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    ∀ e : State d (n+1)≃State d (n+1),
      (∀y,e y=chartT C.frame C.p1 R (t,y)) →
      let L := fun a=>Real.log (obs e (raw k b) a/rdens (prior C) R t a)
      let value := fun y : State d (n+1)=>
        let x' := center (t • R.adjoint) (e y)
        let δ := -fitted C.frame C.p1 t y.1 (R.adjoint y.2)-gradient (logDensity (prior C) (1-t^2)) x'
        let z := rawZ k p b y
        let H := VisitGainTimeInitialHessian.matrix C t x'
        (∑ i : Fin d,dir L (α • Sdir n i) (e y)*
          (t*hess (prior C) (1-t^2) x' (basisDir i) δ+
            dir L (I R (Hvec (prior C) (1-t^2) x' (basisDir i))) (e y)))-s*inner ℝ z (H z)
      (∫⁻ y,ENNReal.ofReal |value y| ∂μ)=
        ∫⁻ x,∫⁻ y,directTest C (t,((s,x),(readBlock 0 y,
          z (Λ.condKernel x) β (normalizedRead β e₀ y))))
          ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e₀) β).fst ∂Λ.fst := by
  intro Λ n R β c b α s e₀ μ hK e he L value
  let φ : X×(X×X)→ℝ≥0∞ := fun a=>directTest C (t,((s,a.1),a.2))
  have hφ : Measurable φ := (measurable_test C).comp
    (measurable_const.prodMk ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have ht' : t∈Icc (0:ℝ) (1/2) := ⟨ht.1.le,ht.2.le⟩
  have hOld (y : State d (n+1)) : ENNReal.ofReal |value y|=
      φ (y.1,(readBlock 0 y.2,rawZ k p b y)) := by
    let q : TestParam d := (t,((s,y.1),(readBlock 0 y.2,rawZ k p b y)))
    let x' := center (t • R.adjoint) (e y)
    have η := VisitGainTimeInitialNativeDirectRead.actual (h:=h) C g₁ g₂ hp ht k hk hkP e he y
    change value y=inner ℝ ((VisitGainTimeInitialHessian.matrix C t x') (rawZ k p b y))
        (perturbation C q) at η
    have hX : x'=centre C q :=
      (VisitGainTimeInitialPhysicalReadback.actual C ht' e he y).1
    obtain ⟨hR,_,_⟩ := geometry C q
    change ENNReal.ofReal |value y|=directTest C q
    rw [η,hX]
    unfold directTest
    rw [hR,clipped_eq q ht',show clipClock q.1=t from clipClock_eq ht']
  calc
    _ = ∫⁻ y,φ (y.1,(readBlock 0 y.2,rawZ k p b y)) ∂μ := lintegral_congr hOld
    _ = _ := VisitGainTimeInitialRawObservable.actual (h:=h) C hξ depth history jstep time
      g₁ g₂ hp k hk hkP φ hφ hK

#print axioms log_ident
#print axioms measurable_test
#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialDirectTransfer
