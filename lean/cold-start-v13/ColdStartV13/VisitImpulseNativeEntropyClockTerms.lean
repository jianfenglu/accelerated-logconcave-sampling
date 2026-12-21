import ColdStartV13.VisitImpulseNativeEntropyUniformFixed
import ColdStartV13.VisitImpulseNativeStaticNamedRaw
import ColdStartV13.VisitImpulseNativeStaticInitialRead

namespace ColdStartV13.VisitImpulseNativeEntropyClockTerms
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.VisitInitialEntropyMaterial ColdStartV13.VisitTimeChartJacobi
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.VisitChartContinuity
open scoped BigOperators ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.VisitImpulseScheduledFibrePrice ColdStartV13.VisitImpulseInitialBlockRN
open ColdStartV13.InitialBlockCoordinates ColdStartV13.ExponentialSquareMoment
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.FisherHeatPointwise
open ColdStartV13.VisitImpulseNativeCompactDefectRead ColdStartV13.VisitImpulseNativeStaticPhaseLog
open ColdStartV13.VisitImpulseCompactObservedRaw
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

def root (C : Data d) (w : N C.p h) : Root C.p := ⟨w.val.2.1,w.property.2⟩

def addr (C : Data d) (hH : h+1=C.H) (w : N C.p h) : Prefix C.p C.H :=
  ⟨⟨w.val.1.val,by have := w.property.1; omega⟩,w.val.2.2⟩

private theorem reindex_map {m n : ℕ} (he : m=n) (μ : Measure (State d (m+1))) :
    reindex (congrArg (·+1) he) μ=
      μ.map (Prod.map id (castArray (congrArg (·+1) he))) := by
  subst n
  have hi : (Prod.map id (castArray (d:=d) (rfl : m+1=m+1))) =
      (id : State d (m+1)→State d (m+1)) := by
    funext z
    cases z
    rfl
  rw [hi,Measure.map_id]
  rfl

/-- The original projected entropy at one real sampled length has
one and the same law for all auxiliary precision readouts. Each
root and local term now lives on its canonical signed clock source,
not just an existential static defect renderer. -/
theorem actual (C : Data d) (hH : h+1=C.H) (hd : h≤C.k) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ : ℝ) :
    let F := C.frame
    let Pbase := gibbs (scaledPotential C.U C.a)
    let p := C.p
    let n := M p h
    let nw := Wn p h
    let H := h+1
    let n₀ := (paddedRows p H nw g₁ g₂).length
    let ζ : Fin n₀→ℝ := fun _=>1
    let eqn : n₀+1=n := congrArg (·+1) (paddedRows_length p H nw g₁ g₂)
    let Λ := phaseLaw F h ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F h ξ history (jstep+1)).1
    let μ₁ := reindex eqn (inputLaw F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ)
    let η := paddedCoeff p H nw g₁ g₂
    let e₀ := spareCompletion (reduced η ζ)
    let e := fun j : Fin n=>e₀ (j.cast eqn.symm)
    let J := lift (d:=d) (basis (slot (p:=p) (h:=h) none))
    let Q := lift (d:=d) e
    let s := sampleLength (1/16) g₁ g₂
    let R := (heatLaw Pbase 1).prod (stdGaussian X)
    klDiv Λ R≠⊤ →
      ∃ chartLocal : State d n≃State d n, ∃ head : State d n≃ᵐState d n,
        let Φ := head ∘ chartLocal
        let read := fun z : State d n=>(z.1+((1/2:ℝ)*s) • Q.adjoint z.2-
          (1/2:ℝ) • J.adjoint z.2,Q.adjoint z.2)
        let law := (μ₁.map Φ).map read
        let S := (heatLaw Pbase (1-((1/2:ℝ)*s)^2)).prod (stdGaussian X)
        klDiv law S≠⊤ ∧
        ∀ w : ℝ,10≤w →
          let β := precisionGain w
          let v := full β (retained p C.H (fun _=>⟨1,by norm_num⟩) s)
          let R₀ := lift (d:=d) (basis (0:Fin (n₀+1)))
          let μw := rawLaw F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ w
          (klDiv law S).toReal-(klDiv Λ R).toReal ≤
          (∫ z,j Pbase R₀ (chartT F C.p1 R₀) (1/2) z ∂μw)+∑ u : N p h,
            ∫ x,∫ y,logAt C (root C u) (addr C hH u) 1 (x,y)
              ∂(sourceRetainedJoint (Λ.condKernel x) (axis β v) β).fst ∂Λ.fst := by
  intro F Pbase p n nw H n₀ ζ eqn Λ μ₁ η e₀ e J Q s R hKL
  classical
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F h ξ history (jstep+1)).1
  let : IsProbabilityMeasure Pbase := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  obtain ⟨chartLocal,head,jRoot,hRoot,hFin,hW⟩ :=
    VisitImpulseNativeEntropyUniformFixed.actual C hH hd ξ history jstep time g₁ g₂ Pbase hKL
  refine ⟨chartLocal,head,hFin,?_⟩
  intro w hw β v R₀ μw
  have hI := VisitImpulseNativeStaticInitialRead.actual C ξ history jstep time g₁ g₂ w jRoot hRoot
  let G := taggedArray (d:=d) (actualMixedTags H time g₁ g₂ (paths p h))
  let τ := (baseMeasure d).prod (stdGaussian X)
  let gain := spareGain e₀ (Fin.last n₀) β
  let D : (X×X)×(Realization d×X)→State d (n₀+1) := fun z=>
    (z.1.1,attenuateSample (lift e₀) (lift (basis (Fin.last n₀))) gain
      (Real.sqrt (1-gain^2)) z.1.2 (G z.2.1,z.2.2))
  have hLaw : μw=(Λ.prod τ).map D :=
    VisitImpulseNativeStaticNamedRaw.actual F h ξ history jstep H nw time g₁ g₂ (paths p h) ζ w
  have h := hW w hw
  change _ ≤ (∫ z,jRoot z ∂reindex eqn ((Λ.prod τ).map D))+_ at h
  rw [←hLaw] at h
  exact h.trans_eq (congrArg (fun r : ℝ=>r+_) hI)

end
end ColdStartV13.VisitImpulseNativeEntropyClockTerms
#print axioms ColdStartV13.VisitImpulseNativeEntropyClockTerms.actual
