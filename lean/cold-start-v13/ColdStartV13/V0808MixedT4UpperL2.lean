import ColdStartV13.V0808InitialHeldScheduledCETape

/-! Global original-tape L² of the exact canonical upper U; the
sealed ambient high L² is pulled through the literal erase/read map. -/
namespace ColdStartV13.V0808MixedT4UpperL2
open Set MeasureTheory ProbabilityTheory WithLp InformationTheory
open scoped Gradient MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space lift lift_apply)
open ColdStartV13.VisitSparePhysical (basis basis_adjoint precisionGain observedColumn)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitReducedInitialRow (paddedRows)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.V0808InitialFixedArrayPosition (held)
open ColdStartV13.V0808InitialHeldSideHaar (face face_meas rootLift literal_face leftInv)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldScheduledCETape (mark)
open ColdStartV13.V0808MixedHeldCanonicalToFace (heatRef face_mark_continuous)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized sideMass)
open ColdStartV13.V0808MixedHeldNormalizedPosteriorScore (U primal)
open ColdStartV13.V0808OldBracketL1 (likelihood)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

private theorem point (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (f : D.Ambient→ℝ) (hF : ∀y,0<f y)
    (hB : ∀a,0<sideMass D.spare f a) (y : D.Ambient) :
    let a := (face D.spare y).1
    mark D t f a (face D.spare y).2 =
      gradient (held D.reference (1-t^2) (t • D.rootMap.adjoint) f y.2
        (readBlock D.spare y.2) (sideMass D.spare f a)) y.1 := by
  intro a
  let i := D.root
  let j := D.spare
  let R := D.rootMap
  let o := readBlock j y.2
  let P := D.reference
  let : IsProbabilityMeasure P := D.reference_probability
  have hn : 0<D.count := by simp [Inputs.count,paddedRows]
  have hij : i≠j := fun h=>Nat.ne_of_lt hn (congrArg Fin.val h)
  have hr : 0<1-t^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hAr : a=y.2-rootLift j o := congrArg Prod.fst (literal_face j y)
  have hFace : face j y=(a,(y.1,o)) := by rw [hAr]; exact literal_face j y
  have hZero : R.adjoint (rootLift j o)=0 := by
    ext k
    change (lift (basis i)).adjoint (lift (basis j) o) k=0
    rw [basis_adjoint,lift_apply]
    simp [basis,hij]
  have hKeep : R.adjoint a=R.adjoint y.2 := by rw [hAr,map_sub,hZero,sub_zero]
  have hRest (x : X) : V0808InitialHeldSideHaar.restore j (a,(x,o))=(x,y.2) := by
    have hz : face j (x,y.2)=(a,(x,o)) := by rw [hAr]; exact literal_face j (x,y.2)
    rw [←hz]
    exact leftInv j (x,y.2)
  have hFun : (fun x=>Real.log (normalized j f a (x,o))+D.heatField t a x -
        Real.log (VisitComplementDensity.stdDensity o)) =
      held P (1-t^2) (t • R.adjoint) f y.2 o (sideMass j f a) := by
    funext x
    have hP := (gaussian_density_contDiff_pos P hr).2 (x+t • R.adjoint y.2)
    have hO := VisitComplementDensity.stdDensity_pos o
    have hD : 0<f (x,y.2)/sideMass j f a := div_pos (hF _) (hB _)
    unfold held
    change Real.log (f (V0808InitialHeldSideHaar.restore j (a,(x,o)))/sideMass j f a) +
      (-Real.log (density P (1-t^2) (x+t • R.adjoint a)))-Real.log (VisitComplementDensity.stdDensity o) =
      Real.log ((f (x,y.2)/sideMass j f a)/
        (density P (1-t^2) (x+t • R.adjoint y.2)*VisitComplementDensity.stdDensity o))
    rw [hKeep,hRest,Real.log_div hD.ne' (mul_pos hP hO).ne',Real.log_mul hP.ne' hO.ne']
    ring
  have ho : (face j y).2=(y.1,o) := congrArg Prod.snd hFace
  rw [ho,←hFun]
  change primal (fderiv ℝ (fun x=>Real.log (normalized j f a (x,o))+D.heatField t a x) y.1) =
    primal (fderiv ℝ (fun x=>Real.log (normalized j f a (x,o))+D.heatField t a x -
      Real.log (VisitComplementDensity.stdDensity o)) y.1)
  rw [fderiv_sub_const]

theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hv : 10≤v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rv : D.Factor E v) :
    let H := D.highFaceMark t rv.fullDensity
    Continuous H ∧ MemLp H 2 ((D.fullLaw E v).map (face D.spare)) := by
  intro H
  let P := D.reference
  let : IsProbabilityMeasure P := D.reference_probability
  let ν := heatLaw P 1
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw P 1
  have hr : 0<1-t^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hL : klDiv (phaseLaw D.C.frame D.depth D.ξ D.hist (D.step+1))
      (ν.prod (stdGaussian X))≠⊤ :=
    V0808GainOldEntropy.actual D.C.frame D.depth hξ D.hist D.step P
  let k := likelihood D.C D.depth D.ξ D.hist D.step v
  obtain ⟨hk,hkp,hLaw⟩ :=
    (V0808CanonicalOldLikelihood.actual D.C.frame D.depth hξ D.hist D.step).2 v hv
  obtain ⟨_,_,_,_,_,_,_,_,_,hE,hEi⟩ := V0808InitialPositionSelectedChart.actual D.C ht D.root E he
  let b := observedColumn (spareCompletion D.retainedColumn) D.spare (precisionGain v)
  let f : D.Ambient→ℝ := obs E (raw k b)
  have hf : rv.fullDensity=f :=
    V0808InitialHeldChosenDensity.actual D.C.frame D.depth hξ D.hist D.step D.H D.nw D.time D.C.p1
      D.g₁ D.g₂ D.paths hpaths D.reduction (fun a=>(D.reduction_bounds a).1)
      (fun a=>(D.reduction_bounds a).2) hv k hk hkp hLaw E hE hEi rv.fullDensity
      rv.fullSmooth.continuous rv.fullPos rv.fullLaw
  let B := fun y : D.Ambient=>sideMass D.spare rv.fullDensity (face D.spare y).1
  have hB : ∀ᵐ y ∂D.fullLaw E v,0<B y := ae_of_all _ (fun y=>rv.sideMassPos _)
  have hA := (V0808InitialActualHighHeldIntegrable.actual D.C D.depth hξ D.hist D.step D.H D.nw D.time
      D.g₁ D.g₂ D.paths hpaths ν hL ht hv k hk hkp hLaw E he B hB).1
  have hEq : (H ∘ face D.spare) =
      fun y=>gradient (held P (1-t^2) (t • D.rootMap.adjoint) f y.2 (readBlock D.spare y.2) (B y)) y.1 := by
    funext y
    exact (point D ht rv.fullDensity rv.fullPos rv.sideMassPos y).trans
      (congrArg (fun f' : D.Ambient→ℝ=>
        gradient (held P (1-t^2) (t • D.rootMap.adjoint) f' y.2 (readBlock D.spare y.2) (B y)) y.1) hf)
  have hMeas : Continuous H := face_mark_continuous D.spare rv.fullDensity
    (rv.fullSmooth.of_le (by norm_num)) rv.fullPos rv.sideMassPos P hr t D.rootMap
  refine ⟨hMeas,(memLp_map_measure_iff hMeas.aestronglyMeasurable (face_meas D.spare).aemeasurable).2 ?_⟩
  rw [hEq]
  exact hA

end
end ColdStartV13.V0808MixedT4UpperL2
#assert_standard_axioms ColdStartV13.V0808MixedT4UpperL2.actual
